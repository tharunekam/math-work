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


parser = argparse.ArgumentParser(description="Compile the E64 Hall and radius-four extension.")
parser.add_argument("--capsule", required=True, type=Path)
parser.add_argument("--geometry", required=True, type=Path)
parser.add_argument("--helper", required=True, type=Path)
parser.add_argument("--example", required=True, type=Path)
parser.add_argument("--bridge", required=True, type=Path)
args = parser.parse_args()
args.geometry = args.geometry.resolve()
args.helper = args.helper.resolve()
args.example = args.example.resolve()
args.bridge = args.bridge.resolve()
assert digest(args.capsule) == CAPSULE_SHA256
capsule = json.loads(args.capsule.read_text())
sources = Path("hall-inputs").resolve()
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
for module in ["Normal35", "PositiveCases", "ClassifierSym", "MaskSeed"]:
    reused[module] = restore_checked_module(
        Path("base-oleans"), module, capsule["files"][module + ".lean"]["sha256"]
    )
(results / "reused.json").write_text(json.dumps(reused, indent=2) + "\n")
targets = [
    ("ClassifierHallGeometry", args.geometry),
    ("ClassifierHall", args.helper),
    ("ClassifierCertificateBridge", args.bridge),
    ("ClassifierHallExample", args.example),
]
receipt = {
    "session_id": "sess-20261210-0059-a615",
    "status": "IN_PROGRESS",
    "compiler": version,
    "formal_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
    "previous_run": PREVIOUS_RUN,
    "worker_commit": os.environ.get("GITHUB_SHA"),
    "workflow_run": os.environ.get("GITHUB_RUN_ID"),
    "capsule_sha256": CAPSULE_SHA256,
    "source_sha256": {name: digest(path) for name, path in targets},
    "scope": "Generic partial Hall and radius-four obstructions, an upper-relation inclusion proof, complete certificate-checker soundness, legacy certificate transport, and a strict finite rejection witness. This does not assert that any full classification certificate is checked.",
}
started = time.monotonic()
try:
    for module, source in targets:
        shutil.copy2(source, results / source.name)
        try:
            pinned_programs.compile_module(module, source, results, timeout=900)
        finally:
            for suffix in [".stdout", ".json"]:
                path = results / (module + suffix)
                if path.exists():
                    print(json.dumps({"file": path.name, "content": path.read_text()}), flush=True)
    receipt["status"] = "KERNEL_VERIFIED_HELPERS"
except Exception as exc:
    receipt["status"] = "FAILED"
    receipt["error"] = str(exc)
    raise
finally:
    receipt["seconds"] = time.monotonic() - started
    (results / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
