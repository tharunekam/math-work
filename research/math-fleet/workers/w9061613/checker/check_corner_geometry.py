"""Check the new geometric projection lemmas with the official Windows Lean kernel."""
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
modules = [
    ("NineHoles", "", []),
    ("Zones", "", ["PentominoNineHoles.some_usable_corner"]),
    ("LocalObstructions", "", ["PentominoCornerPairs.blocks"]),
    ("Reflection", "nine", ["PentominoCornerPairs.reflect_both", "PentominoCornerPairs.reflected_witness"]),
    ("CornerCrop", "nine", ["PentominoCornerCrop.excluded_anchors", "PentominoCornerCrop.fifteen_candidates", "PentominoCornerCrop.restrict_cover"]),
    ("Resolution", "resolution", []),
    ("ResolutionPages", "resolution", ["PentominoResolution.page"]),
    ("MaskBridge", "nine", ["PentominoResolution.sat_mask", "PentominoResolution.horn_clause"]),
    ("RowScan", "nine", ["PentominoRowScan.execute_mem", "PentominoRowScan.successor_mem"]),
    ("LabelledFrontier", "nine", ["PentominoOrdinaryFrontier.step_phase", "PentominoOrdinaryFrontier.closed_step"]),
]
for module, folder, declarations in modules:
    basename = module + ".lean"
    shutil.copyfile(worker / folder / basename, check.BUILD / basename)
    try:
        check.compile_module(lean, module, declarations, report)
    except (ValueError, subprocess.SubprocessError) as exc:
        print(module, exc, flush=True)
        failed.append(module)
report["failed"] = failed
report["complete"] = not failed
check.save(check.RESULT / "kernel.json", report)
if failed:
    raise SystemExit(1)
