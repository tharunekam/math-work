"""Kernel-check the independent generated root groups and retain every subprocess receipt."""
import concurrent.futures
import json
import os
from pathlib import Path
import re
import subprocess
import sys

root, results, lean = map(Path, sys.argv[1:4])
root = root.resolve()
directory = root / "MathFleet/W406/Forest47"
results.mkdir(exist_ok=True)
env = dict(os.environ, LEAN_PATH=str(root))
def build(source):
    argv = [str(lean), "-j1", "-M", "2400", "-DwarningAsError=true", "--root=" + str(root),
            "-o", str(source.with_suffix(".olean")), str(source)]
    run = subprocess.run(argv, env=env, capture_output=True, encoding="utf-8")
    (results / (source.stem + ".json")).write_text(json.dumps({
        "source": str(source.relative_to(root)), "command": argv, "exit": run.returncode,
        "stdout": run.stdout, "stderr": run.stderr}))
    if run.returncode or run.stderr or re.search(r"\b(?:warning|error):", run.stdout):
        raise RuntimeError(f"{source}: {run.stdout}{run.stderr}")
    if source.stem.startswith("SmallGroup") or source.stem == "SmallFrontier":
        if "does not depend on any axioms" not in run.stdout and not re.fullmatch(
                r"'[^']+' depends on axioms: \[(?:propext|Classical\.choice|Quot\.sound)(?:, (?:propext|Classical\.choice|Quot\.sound))*\]\s*", run.stdout):
            raise RuntimeError(f"unexpected axioms at {source}: {run.stdout}")

def group(index):
    mark = f"{index:03d}"
    parts = sorted(directory.glob("Small" + mark + "Part*.lean"))
    for source in parts:
        build(source)
    build(directory / ("SmallGroup" + mark + ".lean"))
    print(f"Completed original group {mark} ({len(parts)} proof modules)", flush=True)

build(root / "MathFleet/W114/ZeroThree.lean")
build(directory / "Cuts.lean")
with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.environ.get("LEAN_WORKERS","2"))) as executor:
    list(executor.map(group, range(155)))
build(directory / "SmallFrontier.lean")
