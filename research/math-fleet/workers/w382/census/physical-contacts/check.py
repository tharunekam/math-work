"""Join the original 128 left pages and 91 continuation pages in the Lean kernel."""
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import time
import zipfile

HERE = Path(__file__).resolve().parent
WORKER = HERE.parent.parent
REPOSITORY = "tharunekam/math-work"
COMPILER = "Lean (version 4.33.1, x86_64-w64-windows-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
GAPS = re.compile(rb"\b(sorry|admit|sorryAx|native_decide|implemented_by)\b|^\s*axiom\s", re.M)
build, original, prior, lean = (Path(arg).resolve() for arg in sys.argv[1:])
build.mkdir(exist_ok=True, parents=True)
assert os.environ["GITHUB_REPOSITORY"] == REPOSITORY
assert os.environ["GITHUB_REF"] == "refs/heads/research/erdos142-forty-witness-stock-3021e378"
assert subprocess.check_output([lean, "--version"], encoding="utf-8").strip() == COMPILER

def sha(data):
    return hashlib.sha256(data).hexdigest()

def gh(path):
    return subprocess.check_output(["gh", "api", f"repos/{REPOSITORY}/{path}"])

origins = []
def artifact(ident, run, commit, length, expected):
    path = f"actions/artifacts/{ident}"
    meta = json.loads(gh(path))
    assert not meta["expired"] and meta["workflow_run"]["id"] == run
    assert meta["workflow_run"]["head_sha"] == commit
    assert meta["size_in_bytes"] == length and meta["digest"] == "sha256:" + expected
    data = gh(path + "/zip")
    assert len(data) == length and sha(data) == expected
    origins.append({"artifact": ident, "run": run, "commit": commit, "bytes": length, "sha256": expected})
    return zipfile.ZipFile(io.BytesIO(data))

def member(archive, name):
    matches = [path for path in archive.namelist() if PurePosixPath(path).name == name]
    assert len(matches) == 1, (name, matches)
    return archive.read(matches[0])

objects = {}
def restore(archive, module, src_hash=None, obj_hash=None):
    source = member(archive, module + ".lean")
    obj = member(archive, module + ".olean")
    assert len(obj) > 64 and not GAPS.search(source), module
    for expected, data in ((src_hash, source), (obj_hash, obj)):
        if expected:
            assert sha(data) == expected, module
    for suffix, data in ((".lean", source), (".olean", obj)):
        target = build / (module + suffix)
        if target.exists():
            assert target.read_bytes() == data, module
        else:
            target.write_bytes(data)
    objects[module] = {"source_sha256": sha(source), "object_sha256": sha(obj)}

sys.path[:0] = [str(original / "boundary"), str(original / "census")]
from masked_partition_project import prepare
_, compiler, _, _, _ = prepare(build, prior, lean, "DensePopulation", "Erdos142Interval90.DensePopulation.P23")
assert compiler == COMPILER
with artifact(16047070439, 47761764971, "5e8686849271c59f14a67ee72b024ed223967b63",
              16462028, "b9a026d257f5aed31385661f2a5c9ea620e9c97144fc3cfdf2575d13f8523383") as left:
    receipt = json.loads(member(left, "dense23-upper-receipt.json"))
    assert receipt["compiler"] == compiler and receipt["exit_status"] == 0
    assert len(receipt["axioms"]) == 259
    nested = member(left, "original-dense23.zip")
    assert len(nested) == 16676274 and sha(nested) == "74b02c39ab9e2727b45a4e2a91d2b8fc4fd3d2f599372faa38fc3f812af6d76e"
    modules = ["DensePhysical23Data"] + [f"DensePhysical23Page{i:03}" for i in range(128)]
    assert set(receipt["original_objects"]) == set(modules)
    with zipfile.ZipFile(io.BytesIO(nested)) as pages:
        assert member(pages, "DensePopulation.lean") == (build / "DensePopulation.lean").read_bytes()
        for name in modules:
            rec = receipt["original_objects"][name]
            restore(pages, name, rec["source_sha256"], rec["object_sha256"])
    restore(left, "DensePhysical23Upper", receipt["source_sha256"], receipt["object_sha256"])

with artifact(16027821177, 47705347320, "afaa22550b97ac63032f2a10f5b96afc83771980",
              5222859, "2ce978b0f624d0bd474d4359754017e21d58be1de88dbafe471c4d59852deaa6") as right:
    found = {PurePosixPath(n).stem for n in right.namelist() if n.endswith(".olean")}
    wanted = {"DenseRightSpectrum", "DenseRightScores"} | {f"DenseRightPage{i:04}" for i in range(0, 2894, 32)}
    assert found == wanted
    for name in sorted(wanted):
        restore(right, name)

records = []
def check(module, source, names, expected=None):
    data = source.read_bytes()
    assert not GAPS.search(data) and (expected is None or sha(data) == expected), module
    shutil.copyfile(source, build / (module + ".lean"))
    command = [str(lean), "-DwarningAsError=true", "-j1", "-M4096", "-o", module + ".olean", module + ".lean"]
    log = build / (module + ".log")
    started = time.monotonic()
    with log.open("wb") as stream:
        process = subprocess.run(command, cwd=build, env=os.environ | {"LEAN_PATH": str(build)},
                                 stdout=stream, stderr=subprocess.STDOUT, timeout=3600)
    stdout = log.read_text(encoding="utf-8")
    print(stdout, flush=True)
    assert process.returncode == 0 and not re.search(r"(?m)\b(error|warning):", stdout), module
    audited = {}
    for name in names:
        item = re.search(r"'" + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", stdout, re.S)
        assert item is not None, name
        allowed = {s.strip() for s in (item.group(1) or "").split(",") if s.strip()}
        assert allowed <= ALLOWED, (name, allowed)
        audited[name] = sorted(allowed)
    records.append({"module": module, "command": command, "exit_status": process.returncode,
                    "stdout": stdout, "seconds": time.monotonic() - started, "axioms": audited,
                    "source_sha256": sha(data), "object_sha256": sha((build / (module + ".olean")).read_bytes())})

scope = "Erdos142Interval90.DenseRightSpectrum."
check("DenseRightResults", WORKER / "census/dense-spectrum-recovery/DenseRightResults.lean",
      [scope + "Checked.exact_entries"], "80c1bbe418884eddd2939b6f494febbd1923acc8947055af16c7ac266b959bc7")
check("PhysicalContacts", HERE / "PhysicalContacts.lean",
      [scope + "PhysicalContacts." + name for name in ("physical_contacts_iff", "number_of_boards", "number_of_left_masks")])
archive = WORKER / "native/forty-attainers"
witness_ns = "Erdos142Interval90.FortyWitnesses."
check("FortyWitnesses", archive / "FortyWitnesses.lean",
      [witness_ns + "sound", witness_ns + "each"], "8051e7886bfdca9c76e3865d18893ce2cf1bd6ea43cf99499fabfc2369b0dada")
check("Boards23", archive / "Boards23.lean",
      [witness_ns + "inventory23", witness_ns + "physical23"], "8b8d9166500b5c870517ad2121aacb8e91e63b5acc521cd4ccd7584f6117f14f")
check("PhysicalCovers2317", HERE / "PhysicalCovers2317.lean", [witness_ns + "covers_23_17"])
report = {"commit": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"], "compiler": compiler,
          "archives": origins, "restored_objects": objects, "checks": records, "exit_status": 0}
(build / "physical-contacts.receipt.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
