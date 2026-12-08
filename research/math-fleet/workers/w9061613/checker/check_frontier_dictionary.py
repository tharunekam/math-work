"""Check the finite ordinary-strip certificate with the official Windows Lean kernel."""
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess

project = Path.cwd()
worker = project / "evidence/research/math-fleet/workers/w9061613"
pin = "research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"
loader = project / "bootstrap" / pin
assert subprocess.check_output(["git", "hash-object", str(loader)], text=True).strip() == "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
spec = importlib.util.spec_from_file_location("wincheck", loader)
check = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check)
check.TEMP = Path(os.environ["RUNNER_TEMP"]) / ("pentomino-" + os.environ["GITHUB_RUN_ID"])
check.BUILD = check.TEMP / "build"
check.RESULT = project / "results"
check.BUILD.mkdir(parents=True)
(check.RESULT / "sources").mkdir(parents=True)
head = subprocess.check_output(["git", "-C", "evidence", "rev-parse", "HEAD"], text=True).strip()
assert head == os.environ["GITHUB_SHA"]
lean = check.toolchain()
version = subprocess.check_output([str(lean), "--version"], text=True, encoding="utf-8").strip()
assert check.KERNEL in version
report = {"head": head, "version": version, "modules": {}, "complete": False}
failed = []
prefix = "PentominoOrdinaryFrontier."
envelope = "nine/envelope"
modules = [
    ("RowScan", "nine", ["PentominoRowScan.execute_mem", "PentominoRowScan.successor_mem"]),
    ("LabelledFrontier", "nine", [prefix + "closed_step"]),
    ("FrontierSeams", envelope, [prefix + "partner_shape", prefix + "seam_entry"]),
    ("FrontierPaths", envelope, [prefix + "actual_partner", prefix + "contains_path"]),
]
modules.extend((f"FrontierData{i:02d}", envelope, []) for i in range(33))
modules.extend([
    ("FrontierDictionary", envelope, []),
    ("FrontierChecks", envelope, [prefix + "origin", prefix + "dictionary_certificates"]),
    ("FrontierCalibration", envelope, [prefix + "calibrated_bucket", prefix + "initial_bucket"]),
])
for module, folder, declarations in modules:
    basename = module + ".lean"
    shutil.copyfile(worker / folder / basename, check.BUILD / basename)
    check.compile_module(lean, module, declarations, report)
report["complete"] = True
check.save(check.RESULT / "kernel.json", report)
