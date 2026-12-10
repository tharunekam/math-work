"""Recheck changed joins using the exact previously checked leaf objects."""
import argparse
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

CAPSULE_SHA256 = "841c82930c10503ba1382dc451166365e4c3ea46f23e045b257bec6902ea9136"
PREVIOUS_RUN = 47716471019

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def restore_checked_module(directory, module, source_sha256):
    receipt = json.loads((directory / (module + ".json")).read_text())
    assert receipt["status"] == "VERIFIED", (module, receipt)
    assert receipt["source_sha256"] == source_sha256, module
    assert receipt["formal"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    assert receipt["mathlib"] == "0df444a360eaa60ab8c11dca51a86af692955474"
    assert receipt["lean"].startswith("Lean (version 4.33.1,")
    assert set().union(*(set(xs) for xs in receipt["axioms"].values())) <= {
        "propext", "Classical.choice", "Quot.sound"
    }
    assert module + ".olean" in receipt["objects"]
    for name, expected in receipt["objects"].items():
        assert Path(name).name == name
        source = directory / name
        assert digest(source) == expected, name
        shutil.copy2(source, name)
    return receipt

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--capsule", required=True, type=Path)
parser.add_argument("--support", required=True, type=Path)
parser.add_argument("--helper", required=True, type=Path)
parser.add_argument("--mask", required=True, type=int)
args = parser.parse_args()
args.support = args.support.resolve()
args.helper = args.helper.resolve()
assert digest(args.capsule) == CAPSULE_SHA256
capsule = json.loads(args.capsule.read_text())
sources = Path("fuel-inputs").resolve()
sources.mkdir(exist_ok=True)
for name, entry in capsule["files"].items():
    assert Path(name).name == name
    raw = gzip.decompress(base64.b64decode(entry["gzip_base64"], validate=True))
    assert hashlib.sha256(raw).hexdigest() == entry["sha256"], name
    (sources / name).write_bytes(raw)
sys.path.insert(0, str(sources))
import pinned_programs

version = pinned_programs.verify_environment()
results = Path("results").resolve()
results.mkdir(exist_ok=True)
(results / "version.txt").write_text(version + "\n")
(results / "capsule.sha256").write_text(CAPSULE_SHA256 + "\n")
reused = {}
for module in ["Normal35", "PositiveCases", "ClassifierSym", "MaskSeed",
               "TailCatalogue", "PackedCert", "AllProgramCore"]:
    reused[module] = restore_checked_module(
        Path("base-oleans"), module, capsule["files"][module + ".lean"]["sha256"]
    )
solver = sources / "sym_search"
subprocess.run(["c++", "-std=c++17", "-O3", str(sources / "sym_search.cpp"),
                "-o", str(solver)], check=True)
trace = sources / ("mask-" + str(args.mask))
run = subprocess.run([str(solver), str(args.mask), "0", str(trace)],
                     capture_output=True, text=True, check=True)
count = json.loads(run.stdout)
fixture = next(row for row in json.loads((sources / "sym-enumeration.json").read_text())["cases"]
               if row["mask"] == args.mask)
for field in ["nodes", "dead", "models", "sym_splits", "depth", "complete"]:
    assert count[field] == fixture[field], (field, count[field], fixture[field])
original = sources / "original-shards"
revised = sources / "fuel-shards"
generator = sources / "program_shards.py"
subprocess.run([sys.executable, str(generator), str(args.mask), str(trace.with_suffix(".tokens")),
                str(original), "--classifier", str(sources / "ClassifierSym.lean"),
                "--leaf", "255", "--bundle", "4096"], check=True)
subprocess.run([sys.executable, str(args.support / "patch_fuel.py"),
                str(generator), str(sources / "fuel_shards.py")], check=True)
subprocess.run([sys.executable, str(sources / "fuel_shards.py"), str(args.mask),
                str(trace.with_suffix(".tokens")), str(revised), "--classifier",
                str(sources / "ClassifierSym.lean"), "--leaf", "255", "--bundle", "4096"], check=True)
before = json.loads((original / "index.json").read_text())
after = json.loads((revised / "index.json").read_text())
assert before["bundles"] == after["bundles"]
assert before["join"] == after["join"]
for leaf in after["bundles"]:
    reused[leaf["module"]] = restore_checked_module(Path("leaf-oleans"), leaf["module"], leaf["sha256"])
(results / "reused.json").write_text(json.dumps(reused, indent=2) + "\n")
shutil.copy2(revised / "index.json", results / "index.json")
started = time.monotonic()
pinned_programs.compile_module("ClassifierFuel", args.helper, results, timeout=900)
shutil.copy2(args.helper, results / "ClassifierFuel.lean")
for row in after["join_modules"] + [after["join"]]:
    source = revised / (row["module"] + ".lean")
    assert digest(source) == row["sha256"]
    shutil.copy2(source, results / source.name)
    pinned_programs.compile_module(row["module"], source, results, timeout=1800)
(results / "receipt.json").write_text(json.dumps({
    "session_id": "sess-20261210-0059-a615",
    "status": "KERNEL_VERIFIED_PARAMETRIC_JOIN",
    "mask": args.mask,
    "compiler": version,
    "previous_run": PREVIOUS_RUN,
    "worker_commit": os.environ.get("GITHUB_SHA"),
    "workflow_run": os.environ.get("GITHUB_RUN_ID"),
    "capsule_sha256": CAPSULE_SHA256,
    "leaf_modules": [row["module"] for row in after["bundles"]],
    "new_join_modules": [row["module"] for row in after["join_modules"]],
    "final_declaration": "Cage70.Checker.verifiedProgram" + str(args.mask),
    "seconds": time.monotonic() - started,
    "scope": "The original program and all leaf sources are byte-identical. Changed joins were compiled against the exact prior checked dependency objects. This receipt establishes one complete mask."
}, indent=2) + "\n")
