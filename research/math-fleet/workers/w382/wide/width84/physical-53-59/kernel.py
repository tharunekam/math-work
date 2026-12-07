"""Compile the source-bound split proofs with ordinary Lean and retain each original result."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
width84 = here.parent
worker = width84.parents[1]
sys.path.insert(0, str(worker / "extrema"))
from check import COMPILER, PIN, audit, kernel

mode, build_name, generated_name, group = sys.argv[1:]
build = Path(build_name).resolve()
generated = Path(generated_name).resolve()
exports = json.loads((generated / "exports.json").read_text())
manifest = json.loads((here / "source-manifest.json").read_text())
toolchain = subprocess.check_output(["lean", "+" + PIN, "--version"], text=True).strip()
if COMPILER not in toolchain or not (build / "MaskCapacity20Complete.olean").is_file():
    raise RuntimeError("compiler or original capacity table missing")
dest = Path("receipt-" + mode + "-" + group).resolve()
dest.mkdir(exist_ok=True)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def compile_source(source):
    name = source.stem
    shutil.copyfile(source, build / source.name)
    kernel(build, name)
    files = {}
    for suffix in [".lean", ".olean", ".command", ".log"]:
        file = build / (name + suffix)
        shutil.copyfile(file, dest / file.name)
        files[suffix] = sha(file)
    return dict(source_sha256=files[".lean"], object_sha256=files[".olean"],
                command=(build / (name + ".command")).read_text().strip(),
                stdout=(build / (name + ".log")).read_text(), exit_status=0)

if mode == "prepare":
    predecessor = Path("prior/research/math-fleet/workers/w128/extrema/Extrema.lean")
    raw = predecessor.read_bytes()
    assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == "a91c26ff6ca9e331a49b816bf8dda6ea87b0f67c"
    sources = [predecessor, worker / "census/sparse-midpoint/Sparse33Logic.lean"]
    sources += [width84 / (name + ".lean") for name in
                ["BitPropagation", "InteriorCapacity", "ExteriorSearch", "ExteriorPartition"]]
    sources.append(generated / "Exterior5359Calibration.lean")
    declarations = [("ExteriorPartition", "Erdos142Interval90.ExteriorPartition."+name)
                    for name in ["close", "split_site"]]
    declarations += [("Exterior5359Calibration",name) for name in exports["Exterior5359Calibration"]]
elif mode == "lane":
    index = int(group)
    assert 0 <= index < 16
    names = manifest["lanes"][index]["modules"]
    sources = [generated / (name + ".lean") for name in names]
    declarations = [(name, declaration) for name in names for declaration in exports[name]]
elif mode == "join":
    names = sorted(manifest["parts"])
    receipts = [json.loads(path.read_text()) for path in Path("lanes").glob("**/receipt-lane-*.json")]
    assert len(receipts) == 16
    assert {r["group"] for r in receipts} == {str(i) for i in range(16)}
    assert all(r["commit"] == os.environ["GITHUB_SHA"] and r["compiler"] == toolchain for r in receipts)
    for receipt in receipts:
        lane = manifest["lanes"][int(receipt["group"])]["modules"]
        assert set(receipt["modules"]) == set(lane)
        assert receipt["exit_status"] == 0
        for name in lane:
            row = receipt["modules"][name]
            assert row["source_sha256"] == manifest["parts"][name]["sha256"]
            assert row["object_sha256"] == sha(build / (name + ".olean"))
    assert all((build / (name + ".olean")).is_file() for name in names)
    sources = [generated / "Exterior5359Complete.lean"]
    declarations = [("Exterior5359Complete", exports["Exterior5359Complete"][0])]
else:
    raise ValueError(mode)
results = {source.stem: compile_source(source) for source in sources}
audit_name = "AuditExterior5359" + mode.title() + group
axioms = audit(build, audit_name, declarations)
for suffix in [".lean", ".jsonl", ".command"]:
    audit_file = build / (audit_name + suffix)
    if audit_file.exists():
        shutil.copyfile(audit_file, dest / audit_file.name)
result = {"commit": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
          "mode": mode, "group": group, "compiler": toolchain, "exit_status": 0,
          "modules": results, "axioms": axioms, "original_table": 15983683182}
(dest / ("receipt-" + mode + "-" + group + ".json")).write_text(json.dumps(result, indent=2)+"\n")
print(json.dumps(result))
