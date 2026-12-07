"""Gather the exact closure for the generic pinned stock-kernel checker."""
from pathlib import Path
import os
import json
import shutil
import subprocess
import sys

source = Path(__file__).resolve().parent
candidate = source.parent
output = Path(sys.argv[1]).resolve()
staging = Path(os.environ["RUNNER_TEMP"]) / "w51-center-kernel" / "modules"
checker = staging / "checker" / "check.py"
checker.parent.mkdir(parents=True,exist_ok=True)
shutil.copyfile(candidate/"gate-language/spatial-check/check.py",checker)
target = (source / "target.txt").read_text().strip()
if target not in {"W51CoverageArithmetic", "W51CoverageResult"}:
    raise ValueError(f"Unknown W51 center coverage target {target!r}")
wanted = [target]
handled = set()
collections = [source,candidate/"seven-history",candidate/"western-gap16"]
while wanted:
    module = wanted.pop()
    if module in handled:
        continue
    handled.add(module)
    files = [folder/(module+".lean") for folder in collections if (folder/(module+".lean")).is_file()]
    if len(files)!=1:
        raise ValueError(f"{module} has {len(files)} matching source files")
    path=files[0]
    shutil.copyfile(path,staging/path.name)
    wanted.extend(line.split()[1] for line in path.read_text().splitlines() if line.startswith("import ") and line!="import Init")
print(f"Checking {len(handled)} source-matched modules",flush=True)
process = subprocess.run([sys.executable, str(checker), str(output), target])
receipt = output / "receipt.json"
if receipt.is_file():
    for name, module in json.loads(receipt.read_text())["files"].items():
        if not module["passed"]:
            for diagnostic in module["diagnostics"]:
                print(name, json.dumps(diagnostic, ensure_ascii=False), flush=True)
            diagnostics = (output / (name + ".stderr")).read_text()
            if diagnostics:
                print(name, diagnostics, flush=True)
raise SystemExit(process.returncode)
