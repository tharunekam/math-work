"""Connect the original 21-, 22-, 23- and 24-point stock proofs on the same 90 coordinates."""
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path, PurePosixPath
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
    for population in (23, 24):
        dense(gate["dense"], population, build)
    ensure(stock, build, prior, "DenseCaseFinish")
    root = "Exact90Composition"
    (build / (root + ".lean")).write_bytes((HERE / (root + ".lean")).read_bytes())
    stock.kernel(build, root)
    decls = [(root, "Erdos142Interval90.Exact90.upper90"),
             ("Fibre21Universal", "Erdos142Interval90.Fibre21.Checked.upper21"),
             ("Erdos142Upper42", "Erdos142Interval90.DenseHalves.Global42.exact_twenty_two")]
    decls.extend((f"DensePhysical{p}Complete", f"Erdos142Interval90.DensePopulation.P{p}.upper") for p in (23, 24))
    audit = stock.audit(build, "AuditExact90", decls)
    report = dict(worker=os.environ["GITHUB_SHA"], run=os.environ["GITHUB_RUN_ID"], compiler=version,
                  widths=[45, 90], upper_bound=40, catalogues={"21": total, "22": 265779, "23": 2892, "24": 2},
                  origins=gate, geometric_join=json.loads((build / "thinning-upper42.json").read_bytes())["origins"],
                  axioms=audit, exit_status=0)
    (build / "physical-upper40.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report), flush=True)
