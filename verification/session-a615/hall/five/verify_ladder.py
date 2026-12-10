"""Verify the interval balance on the original incidence geometry."""
import argparse
import base64
import gzip
import zipfile
import io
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


root = Path("../evidence").resolve()
excess = root / "research/math-fleet/workers/w878/excess"
capsule_file = root / "research/math-fleet/workers/w878/search/pinned-programs-capsule.json"
assert digest(capsule_file) == CAPSULE_SHA256
capsule = json.loads(capsule_file.read_text())
entry = capsule["files"]["pinned_programs.py"]
raw = gzip.decompress(base64.b64decode(entry["gzip_base64"], validate=True))
assert hashlib.sha256(raw).hexdigest() == entry["sha256"]
Path("pinned_programs.py").write_bytes(raw)
sys.path.insert(0, str(Path.cwd()))
import pinned_programs

version = pinned_programs.verify_environment()
results = Path("results").resolve()
results.mkdir(exist_ok=True)
plain = gzip.decompress(base64.b64decode(capsule["files"]["Normal35.lean"]["gzip_base64"], validate=True))
assert hashlib.sha256(plain).hexdigest() == "42555892d970cef5c79c090b3c83536e578d574cf8630f1a3e067e33eddd4fd3"
Path("OriginalNormal35.lean").write_bytes(plain)
subprocess.run([sys.executable, str(excess/"centered_normal.py"), "OriginalNormal35.lean", "Normal35.lean"],check=True)

dependencies = [("Normal35", Path("Normal35.lean").resolve())]
dependencies.extend((m,excess/(m+".lean")) for m in ["Excess","Geometry","RootCounts"])
dependencies.extend((m,root/"lemmas"/(m+".lean")) for m in [
    "RootMoments","ClassifierDistanceBalance","ClassifierDistanceBudget",
    "ClassifierRootDistance","ClassifierMaxRoot","ClassifierGlobalRoot"])
parent = Path("global-oleans")
provenance = json.loads((parent / "receipt.json").read_text())
assert provenance["status"] == "KERNEL_VERIFIED_HELPERS"
assert provenance["worker_commit"] == "94f0804ff8368f81bdc94518ab9ce462db915b72"
assert provenance["workflow_run"] == "48458068770"
reuse = {}
for module, source in dependencies:
    assert digest(source) == provenance["source_sha256"][module]
    r = restore_checked_module(parent, module, digest(source))
    assert digest(parent/(module+".stdout")) == r["stdout_sha256"]
    reuse[module] = r
(results/"dependencies.json").write_text(json.dumps(reuse, indent=2)+"\n")
archive = json.loads((root / "verification/session-a615/hall/cycles/verified-artifact.json").read_text())
data = base64.b64decode(archive["zip_base64"],validate=True)
assert hashlib.sha256(data).hexdigest() == archive["zip_sha256"] == "da03c7850564f205ab5ea177af542c0ce4ccd7ff87b6779ae47197df8298709e"
cycles = Path("checked-cycles")
cycles.mkdir(exist_ok=True)
with zipfile.ZipFile(io.BytesIO(data)) as zf:
    for name in zf.namelist():
        assert Path(name).name == name
        (cycles / name).write_bytes(zf.read(name))
prior = json.loads((cycles / "receipt.json").read_text())
assert prior["status"] == "KERNEL_VERIFIED_HELPERS" and prior["workflow_run"] == "48461059936"
assert prior["previous_run"] == provenance["workflow_run"]
for m in ["ClassifierHallFiveCycles","ClassifierHallCrossing","ClassifierHallThird"]:
    path = root / "verification/session-a615/hall" / (m + ".lean")
    assert digest(path) == prior["source_sha256"][m]
    rec = restore_checked_module(cycles,m,digest(path))
    assert digest(cycles/(m+".stdout")) == rec["stdout_sha256"]
    reuse[m] = rec
(results/"dependencies.json").write_text(json.dumps(reuse, indent=2)+"\n")
modules = ["ClassifierStripNode","ClassifierFiveStrip"]
targets = {m: root / "lemmas" / (m + ".lean") for m in modules}
receipt = {
    "session_id": "sess-20261210-0059-a615",
    "status": "IN_PROGRESS",
    "compiler": version,
    "formal_commit": pinned_programs.FORMAL,
    "mathlib_commit": pinned_programs.MATHLIB,
    "previous_run": prior["workflow_run"],
    "worker_commit": os.environ.get("GITHUB_SHA"),
    "workflow_run": os.environ.get("GITHUB_RUN_ID"),
    "capsule_sha256": CAPSULE_SHA256,
    "source_sha256": {m: digest(path) for m, path in targets.items()},
    "scope": "Conditional six-vertex ladder for a maximal score of five under catalogue and the 4396 classification. No exhaustive mask claimed.",
}
started = time.monotonic()
try:
    for module, source in targets.items():
        shutil.copy2(source, results/source.name)
        pinned_programs.compile_module(module, source, results, timeout=120)
    receipt["status"] = "KERNEL_VERIFIED_HELPERS"
    receipt["exit_status"] = 0
except Exception as exc:
    receipt["status"] = "FAILED"
    receipt["error"] = str(exc)
    raise
finally:
    receipt["seconds"] = time.monotonic() - started
    (results / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    for name in [m+s for m in modules for s in [".stdout",".json"]] + ["receipt.json"]:
        path = results / name
        if path.exists():
            print(json.dumps({"file": name, "content": path.read_text()}), flush=True)
