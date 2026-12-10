"""Kernel check the parent matrices and every symmetry witness."""
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import time

CAPSULE_SHA256 = "841c82930c10503ba1382dc451166365e4c3ea46f23e045b257bec6902ea9136"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

root = Path("../evidence").resolve()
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
modules = ["ClassifierTwinsMatrix", "ClassifierTwinsRows", "ClassifierTwinsFinite",
           "ClassifierTwinsCover", "ClassifierTwins"]
targets = {m: root / "lemmas" / (m + ".lean") for m in modules}
receipt = {
    "session_id": "sess-20261210-0059-a615",
    "status": "IN_PROGRESS",
    "compiler": version,
    "formal_commit": pinned_programs.FORMAL,
    "mathlib_commit": pinned_programs.MATHLIB,
    "worker_commit": os.environ.get("GITHUB_SHA"),
    "workflow_run": os.environ.get("GITHUB_RUN_ID"),
    "capsule_sha256": CAPSULE_SHA256,
    "source_sha256": {m: digest(path) for m, path in targets.items()},
    "scope": "Orbit reduction for contracted parent matrices. Completion of the remaining graph is separate.",
}
started = time.monotonic()
try:
    for module, source in targets.items():
        shutil.copy2(source, results/source.name)
        pinned_programs.compile_module(module, source, results, timeout=1050)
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
