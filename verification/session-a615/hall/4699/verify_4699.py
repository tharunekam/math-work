"""Bounded diagnostic and complete independent kernel replay for mask4699."""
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
args = parser.parse_args()
args.support = args.support.resolve()
assert digest(args.capsule) == CAPSULE_SHA256
capsule = json.loads(args.capsule.read_text())
sources = Path("mask4699-inputs").resolve()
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
assert fixture["fixture"]["mask"] == 4699
assert fixture["fixture"]["complete"] and fixture["fixture"]["nodes"] == 38697
assert fixture["fixture"]["models"] == 0 and fixture["prefix"]["nodes"] == 255
assert fixture["full_roundtrip"] == "identical"
# Check that the standalone diagnostic producer differs from the pinned
# original solely by namespace and the documented priority tie breaker.
original = (sources / "AllProgramCore.lean").read_text()
original = original[original.index("namespace Program"):original.index("end Program") + len("end Program")]
expected = original.replace("namespace Program", "namespace SizedProgram").replace("end Program", "end SizedProgram")
expected = expected.replace(" + (if v < 31 then 100 else 0) + v",
    " + (if v < 31 then 100 else 0) +\n      128 * deficit + (if v < 16 then 15 - v else v)")
assert expected in (args.support / "SizedCertificate.lean").read_text()
names = ["SizedCertificate", "Mask4699Prefix", "ClassifierMask4699"]
targets = [(name, args.support / (name + ".lean")) for name in names]
receipt = {
    "session_id": "sess-20261210-0059-a615",
    "status": "IN_PROGRESS",
    "mask": 4699, "enumeration_fixture": fixture["fixture"],
    "compiler": version, "formal_commit": pinned_programs.FORMAL,
    "mathlib_commit": pinned_programs.MATHLIB,
    "previous_run": PREVIOUS_RUN,
    "worker_commit": os.environ.get("GITHUB_SHA"),
    "workflow_run": os.environ.get("GITHUB_RUN_ID"),
    "capsule_sha256": CAPSULE_SHA256,
    "source_sha256": {name: digest(path) for name, path in targets},
    "source_bytes": {name: path.stat().st_size for name, path in targets},
    "scope": "The 255-node prefix must agree with the external transcript and pass checkSeed before the full 38,697-node mask is attempted. Only successful full checkFrom evaluation and the classification theorem constitute a complete mask verdict. Quotation supplies numerical data only.",
    "timing": {},
}
started = time.monotonic()
try:
    for module, source in targets:
        shutil.copy2(source, results / source.name)
        before = time.monotonic()
        try:
            timeout = 1800 if module == "ClassifierMask4699" else 120
            pinned_programs.compile_module(module, source, results, timeout=timeout)
        finally:
            receipt["timing"][module] = {"wall_seconds": time.monotonic() - before}
            for suffix in [".stdout", ".json"]:
                path = results / (module + suffix)
                if path.exists():
                    print(json.dumps({"file": path.name, "content": path.read_text()}), flush=True)
        module_record = json.loads((results / (module + ".json")).read_text())
        receipt["timing"][module]["kernel_compile_seconds"] = module_record["seconds"]
        if module == "Mask4699Prefix":
            if module_record["seconds"] > 15:
                raise RuntimeError("The 255-node diagnostic exceeded the 15-second budget; full run not launched")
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
