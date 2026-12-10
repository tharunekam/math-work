"""Bounded diagnostic and complete independent kernel replay for mask4396."""
import argparse
import base64
import gzip
import hashlib
import json
import os
import resource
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
args = parser.parse_args()
args.support = args.support.resolve()
assert digest(args.capsule) == CAPSULE_SHA256
capsule = json.loads(args.capsule.read_text())
sources = Path("mask4396-inputs").resolve()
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
reused = {}
for module in ["Normal35", "PositiveCases", "ClassifierSym", "MaskSeed",
               "TailCatalogue", "PackedCert", "AllProgramCore"]:
    reused[module] = restore_checked_module(
        Path("base-oleans"), module, capsule["files"][module + ".lean"]["sha256"]
    )
    assert digest(Path("base-oleans") / (module + ".stdout")) == reused[module]["stdout_sha256"]
(results / "reused.json").write_text(json.dumps(reused, indent=2) + "\n")
fixture = json.loads((args.support / "fixture.json").read_text())
assert fixture["fixture"]["mask"] == 4396
assert fixture["fixture"]["complete"] and fixture["fixture"]["nodes"] == 22633
assert fixture["fixture"]["models"] == 0 and fixture["prefix"]["nodes"] == 2021
assert fixture["full_roundtrip"] == "identical"
names = ["Mask4396Encoding", "Mask4396Prefix", "ClassifierMask4396"]
targets = [(name, args.support / (name + ".lean")) for name in names]
receipt = {
    "session_id": "sess-20261210-0059-a615",
    "status": "IN_PROGRESS",
    "mask": 4396, "enumeration_fixture": fixture["fixture"],
    "full_token_sha256": fixture["full_token_sha256"],
    "prefix_span": fixture["prefix"]["preorder"],
    "prefix_token_sha256": fixture["prefix"]["token_sha256"],
    "compiler": version, "formal_commit": pinned_programs.FORMAL,
    "mathlib_commit": pinned_programs.MATHLIB,
    "previous_run": PREVIOUS_RUN,
    "worker_commit": os.environ.get("GITHUB_SHA"),
    "workflow_run": os.environ.get("GITHUB_RUN_ID"),
    "capsule_sha256": CAPSULE_SHA256,
    "source_sha256": {name: digest(path) for name, path in targets},
    "source_bytes": {name: path.stat().st_size for name, path in targets},
    "scope": "The 2021-node prefix must agree with the external transcript and pass checkSeed before the full 22,633-node mask is attempted. Only successful full checkFrom evaluation and the classification theorem constitute a complete mask verdict. Quotation supplies numerical data only.",
    "timing": {},
}
started = time.monotonic()
try:
    for module, source in targets:
        shutil.copy2(source, results / source.name)
        before = time.monotonic()
        try:
            timeout = 1800 if module == "ClassifierMask4396" else 120
            pinned_programs.compile_module(module, source, results, timeout=timeout)
        finally:
            receipt["timing"][module] = {
                "wall_seconds": time.monotonic() - before,
                "children_peak_rss_kib": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
            }
            for suffix in [".stdout", ".json"]:
                path = results / (module + suffix)
                if path.exists():
                    print(json.dumps({"file": path.name, "content": path.read_text()}), flush=True)
        module_record = json.loads((results / (module + ".json")).read_text())
        receipt["timing"][module]["kernel_compile_seconds"] = module_record["seconds"]
        if module == "Mask4396Prefix":
            if module_record["seconds"] > 90:
                raise RuntimeError("The 2021-node diagnostic exceeded the 90-second budget; full run not launched")
            receipt["prefix_verified"] = True
            (results / "prefix-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    receipt["status"] = "KERNEL_VERIFIED_MASK"
    receipt["exit_status"] = 0
except Exception as exc:
    receipt["status"] = "FAILED"
    receipt["error"] = str(exc)
    raise
finally:
    receipt["seconds"] = time.monotonic() - started
    (results / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"file": "receipt.json", "content": (results / "receipt.json").read_text()}), flush=True)
