"""Rebuild the complete import closure and every palette-transport declaration on Lean 4.33.1."""
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

build = Path("evidence").resolve()
build.mkdir()
kernel = Path(os.environ["KERNEL"]).resolve()
harness = Path("checker/research/lefttosolve/Erdos19.erdos_19/complete-palette-verification/complete-palette.py")
compile_module = runpy.run_path(str(harness))["compile_module"]
source = Path("worker/research/math-fleet/workers/w9061618/research")
original = Path("research/lefttosolve/Erdos19.erdos_19/palette-transport/E19PaletteTransport.lean")
modules = ["E19Incidence", "E19Canonical", "E19MaskKey", "E19Transpose", "E19Unordered",
           "E19Packed", "E19FastPacked", "E19PaletteDecision", "E19PaletteJoin", "E19PaletteTransport"]
receipts = []
for name in modules:
    path = original if name == "E19PaletteTransport" else source / (name + ".lean")
    shutil.copyfile(path, build / (name + ".lean"))
    receipts.append(compile_module(kernel, build, build, name))
    print(name, "accepted", len(receipts[-1]["audits"]), "declarations", flush=True)
version = subprocess.check_output([str(kernel), "--version"], text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
receipt = {"checked_commit": os.environ["GITHUB_SHA"], "worker_commit": "85bd415955218ddb32cb239b6564db29f03a4f6e",
           "verifier_commit": "80894aaf05408c113f102beb9e2916c0d7beb0e0", "compiler": version, "modules": receipts}
(build / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
