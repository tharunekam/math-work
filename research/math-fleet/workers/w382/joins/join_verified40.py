"""Connect the original 21-, 22-, 23- and 24-point stock proofs on the same 90 coordinates."""
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys
from zipfile import ZipFile

from check_thinning42 import COMPILER, HERE, WORKER, artifact, ensure, zip_entry


def origin(group, name, pin):
    run, worker = group["run"], group["worker"]
    raw, row = artifact(run, name, worker, wait=False)
    assert row["id"] == pin["id"] and row["digest"] == pin["digest"], name
    return raw


def install(zipped, entries, build):
    """Existing native objects may be from Linux. Require identical sources on both platforms."""
    selected = {name for name in entries if Path(name).suffix in (".lean", ".olean")}
    assert all(Path(name).name == name for name in selected)
    assert all(name[:-6] + ".lean" in selected for name in selected if name.endswith(".olean"))
    for name in sorted(selected):
        member = entries[name]
        path = build / name
        if path.exists():
            if name.endswith(".lean"):
                assert path.read_bytes() == zipped.read(member), name
        else:
            with zipped.open(member) as src, path.open("xb") as dst:
                while block := src.read(1024 * 1024):
                    dst.write(block)


def fibre(group, key, name, inner, build, **expected):
    raw = origin(group, name, group[key] if isinstance(key, str) else group["parts"][key])
    with ZipFile(BytesIO(zip_entry(raw, inner + ".zip"))) as z:
        doc = json.loads(z.read("manifest.json"))
        assert len(z.namelist()) == len(set(z.namelist()))
        assert set(z.namelist()) == set(doc["files"]) | {"manifest.json"}
        assert doc["worker"] == group["worker"] and int(doc["run"]) == group["run"]
        assert COMPILER in doc["compiler"] and "4.33.1" in doc["compiler"]
        assert doc["exit_status"] == 0 and all(doc[k] == v for k, v in expected.items())
        for n, fingerprint in doc["files"].items():
            assert PurePosixPath(n).name == n
            digest = sha256()
            with z.open(n) as member:
                while block := member.read(1024 * 1024):
                    digest.update(block)
            assert digest.hexdigest() == fingerprint, n
        install(z, {n: n for n in doc["files"]}, build)
        return {k: v for k, v in doc.items() if k != "files"}


def dense(group, population, build):
    stem = f"DensePhysical{population}"
    raw = origin(group, f"dense-half-{population}-" + group["worker"], group[str(population)])
    with ZipFile(BytesIO(raw)) as z:
        files = [i.filename for i in z.infolist() if not i.is_dir()]
        by_name = {PurePosixPath(n).name: n for n in files}
        assert len(files) == len(by_name)
        doc = json.loads(z.read(by_name[f"dense-{population}-receipt.json"]))
        expected = json.loads((WORKER / "census/dense-populations.json").read_bytes())["populations"][str(population)]
        assert doc["worker"] == group["worker"] and int(doc["run"]) == group["run"]
        assert COMPILER in doc["compiler"] and "4.33.1" in doc["compiler"]
        assert doc["exit_status"] == 0 and doc["population"] == population
        assert all(doc[k] == v for k, v in expected.items())
        required = {stem + "Data", stem + "Complete", "DensePopulation"}
        required.update(f"{stem}Page{i:03}" for i in range(128))
        assert all(m + suffix in by_name for m in required for suffix in (".lean", ".olean"))
        install(z, by_name, build)


def recovered23(build):
    """Load the accepted aggregate and its exact 128 accepted pairs of page declarations."""
    receipt = json.loads((WORKER / "checker/dense23-original-recovery/receipt.json").read_bytes())
    plan = json.loads((WORKER / "census/dense23-recovery/plan.json").read_bytes())
    asset = receipt["original_artifact"]
    group = {"run": receipt["run"], "worker": receipt["worker"]}
    raw = origin(group, asset["name"], asset)
    assert len(raw) == asset["size_in_bytes"]
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    with ZipFile(BytesIO(raw)) as outer:
        assert outer.testzip() is None
        files = [n for n in outer.namelist() if not n.endswith("/")]
        entries = {PurePosixPath(n).name: n for n in files}
        assert len(entries) == len(files)
        report = json.loads(outer.read(entries["dense23-upper-receipt.json"]))
        assert report["source_commit"] == group["worker"] and int(report["run_id"]) == group["run"]
        assert report["theorem"] == "Erdos142Interval90.DensePopulation.P23.upperRecovered"
        assert report["original_artifact"] == plan["artifact"] and report["original_run"] == plan["run"]
        assert report["exit_status"] == 0 and len(report["axioms"]) == 259
        assert all(set(axioms) <= allowed for axioms in report["axioms"].values())
        assert all(command["exit_status"] == 0 for command in report["commands"])
        aggregate = "DensePhysical23Upper"
        for suffix, key in [(".lean", "source_sha256"), (".olean", "object_sha256")]:
            digest = sha256(outer.read(entries[aggregate + suffix])).hexdigest()
            assert digest == report[key] == receipt["stock_output"][key]
        original = outer.read(entries["original-dense23.zip"])
        assert len(original) == plan["bytes"]
        assert sha256(original).hexdigest() == plan["sha256"] == report["original_archive_sha256"]
        with ZipFile(BytesIO(original)) as inner:
            assert inner.testzip() is None
            members = [n for n in inner.namelist() if not n.endswith("/")]
            assert len(members) == len(set(members)) == plan["members"]
            modules = ["DensePhysical23Data", *(f"DensePhysical23Page{i:03}" for i in range(128))]
            assert set(report["original_objects"]) == set(modules)
            selected = {}
            for mod in modules:
                record = report["original_objects"][mod]
                for suffix, key in [(".lean", "source_sha256"), (".olean", "object_sha256"),
                                    (".log", "stdout_sha256")]:
                    name = mod + suffix
                    assert sha256(inner.read(name)).hexdigest() == record[key]
                    if suffix != ".log":
                        selected[name] = name
            assert (build / "DensePopulation.lean").read_bytes() == inner.read("DensePopulation.lean")
            install(inner, selected, build)
        install(outer, {aggregate + s: entries[aggregate + s] for s in (".lean", ".olean")}, build)
    return report["theorem"]

def install_density(stock, build, prior, pin):
    """Restore the exact 2,232-module closure already accepted in the canonical 44-point audit."""
    name = "canonical-interval90-le44-" + pin["worker"]
    raw = origin(pin, name, pin)
    with ZipFile(BytesIO(raw)) as z:
        entries = [n for n in z.namelist() if PurePosixPath(n).name == "canonical44.receipt.json"]
        assert len(entries) == 1
        receipt = json.loads(z.read(entries[0]))
    ns = "Erdos142Interval90.CertifiedContiguous."
    assert pin["run"] == 47609214320 and pin["worker"] == "166192e023bbec7702fabad4c932b04988e8f11a"
    assert receipt["worker"] == pin["worker"] and int(receipt["run"]) == pin["run"]
    assert COMPILER in receipt["compiler"] and receipt["exit_status"] == 0
    assert ns + "exact_density" in receipt["axioms"]
    assert set(receipt["axioms"][ns + "exact_density"]) <= {"propext", "Quot.sound", "Classical.choice"}
    original = build.parent / "original-density"
    subprocess.run([sys.executable, "-I", str(HERE / "canonical44.py"), "restore", str(original), str(prior)], check=True)
    closure = json.loads((original / "canonical44-closure.json").read_bytes())
    assert len(closure) == 2232 and "Combined44" in closure
    for module, fingerprint in closure.items():
        source = original / (module + ".lean")
        assert sha256(source.read_bytes()).hexdigest() == fingerprint
        present = build / source.name
        if present.exists():
            assert present.read_bytes() == source.read_bytes(), module
        else:
            os.link(source, present)
        obj = source.with_suffix(".olean")
        assert obj.is_file()
        if not (build / obj.name).exists():
            os.link(obj, build / obj.name)
    ensure(stock, build, prior, "RemainingCases")
    return [("Combined44", ns + "exact_density"), ("RemainingCases", ns + "upper40_of_two")]


def finish(stock, version, build, prior, gate):
    assert (build / "Erdos142Upper42.olean").is_file()
    group = gate["population21"]
    spec = json.loads((WORKER / "census/fibre21-lanes.json").read_bytes())
    assert len(group["parts"]) == len(spec["lanes"]) == 96
    base = fibre(group, "base", "fibre21-base", "fibre21-base", build, kind="base")
    assert base["pilot"]["words"] == 6 and base["pilot"]["front_nodes"] == 14743
    total = nodes = previous = 0
    for i, lane in enumerate(spec["lanes"]):
        assert lane["index"] == i and lane["first"] == previous
        label = f"fibre21-part-{i}"
        doc = fibre(group, i, label, f"fibre21-part-{i:02}", build, kind="part",
                    index=i, first=previous, stop=lane["stop"], words=lane["expected_words"],
                    front_nodes=lane["front_nodes"], root=f"Fibre21Lane{i:02}")
        total += doc["words"]
        nodes += doc["front_nodes"]
        previous = doc["stop"]
    assert (previous, total, nodes) == (4096, 8281508, 300061102)
    fibre(group, "root", "fibre21-universal", "fibre21-universal", build,
          kind="joined", root="Fibre21Universal", parts=96, words=total)
    root = "Exact90Composition"
    if "dense" in gate:
        dense(gate["dense"], 24, build)
        if gate.get("recovered23"):
            theorem = recovered23(build)
            ensure(stock, build, prior, "DensePair23And24")
            ensure(stock, build, prior, "OnlyPopulation21")
            composition = HERE / "Exact90Recovered.lean"
            additional = [("DensePhysical23Upper", theorem)]
        else:
            dense(gate["dense"], 23, build)
            composition = HERE / "Exact90Composition.lean"
            additional = [("DensePhysical23Complete", "Erdos142Interval90.DensePopulation.P23.upper")]
        additional.append(("DensePhysical24Complete", "Erdos142Interval90.DensePopulation.P24.upper"))
        ensure(stock, build, prior, "DenseCaseFinish")
        counts = {"21": total, "22": 265779, "23": 2892, "24": 2}
    else:
        additional = install_density(stock, build, prior, gate["density"])
        composition = HERE / "Exact90FromDensity.lean"
        counts = {"21": total, "22": 265779}
    (build / (root + ".lean")).write_bytes(composition.read_bytes())
    stock.kernel(build, root)
    decls = [(root, "Erdos142Interval90.Exact90.upper90"),
             ("Fibre21Universal", "Erdos142Interval90.Fibre21.Checked.upper21"),
             ("Erdos142Upper42", "Erdos142Interval90.DenseHalves.Global42.exact_twenty_two"), *additional]
    audit = stock.audit(build, "AuditExact90", decls)
    report = dict(worker=os.environ["GITHUB_SHA"], run=os.environ["GITHUB_RUN_ID"], compiler=version,
                  widths=[45, 90], upper_bound=40, catalogues=counts,
                  origins=gate, geometric_join=json.loads((build / "thinning-upper42.json").read_bytes())["origins"],
                  axioms=audit, exit_status=0)
    (build / "physical-upper40.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report), flush=True)
