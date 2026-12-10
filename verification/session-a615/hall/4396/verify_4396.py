"""Kernel-check the complete mask4396 certificate from compact pure numerical data."""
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
parser.add_argument("--encoding", required=True, type=Path)
parser.add_argument("--source", required=True, type=Path)
args = parser.parse_args()
args.encoding = args.encoding.resolve()
args.source = args.source.resolve()
assert digest(args.capsule) == CAPSULE_SHA256
encoder = args.encoding.read_bytes()
assert hashlib.sha1(b"blob " + str(len(encoder)).encode() + b"\0" + encoder).hexdigest() == "eacbe300377f1f288e7013f1dbd289c9e811d088"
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
fixture = next(row for row in json.loads((sources / "sym-enumeration.json").read_text())["cases"]
               if row["mask"] == 4396)
assert fixture["complete"] and fixture["nodes"] == 22633 and fixture["models"] == 0, fixture
assert fixture["dead"] == 11317, fixture
targets = [("CertificateEncoding", args.encoding), ("ClassifierMask4396", args.source)]
receipt = {
    "session_id": "sess-20261210-0059-a615",
    "status": "IN_PROGRESS",
    "mask": 4396, "enumeration_fixture": fixture,
    "compiler": version, "formal_commit": pinned_programs.FORMAL,
    "mathlib_commit": pinned_programs.MATHLIB,
    "previous_run": PREVIOUS_RUN,
    "worker_commit": os.environ.get("GITHUB_SHA"),
    "workflow_run": os.environ.get("GITHUB_RUN_ID"),
    "capsule_sha256": CAPSULE_SHA256,
    "source_sha256": {name: digest(path) for name, path in targets},
    "source_bytes": {name: path.stat().st_size for name, path in targets},
    "scope": "A complete mask4396 classification conditional on the usual ValidInc, HasTree and tailBlock hypotheses. No claim about other masks or the full classification. Quotation generates numerical data only; checkFrom is independently kernel-evaluated.",
}
started = time.monotonic()
try:
    for module, source in targets:
        shutil.copy2(source, results / source.name)
        try:
            pinned_programs.compile_module(module, source, results, timeout=1800)
        finally:
            for suffix in [".stdout", ".json"]:
                path = results / (module + suffix)
                if path.exists():
                    print(json.dumps({"file": path.name, "content": path.read_text()}), flush=True)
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
