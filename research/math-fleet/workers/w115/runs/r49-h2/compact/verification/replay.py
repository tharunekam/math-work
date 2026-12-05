"""Replay W115's compact certificates using the pinned Lean and Mathlib environment."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("math_work", type=Path)
parser.add_argument("output", type=Path, help="An empty directory for generated modules")
args = parser.parse_args()
report = json.loads(Path(__file__).with_name("receipt.json").read_text())
work = args.output.resolve()
work.mkdir(parents=True, exist_ok=True)
if any(work.iterdir()):
    parser.error("Use an empty output directory for a fresh replay")
environment = os.environ.copy()
environment["LEAN_PATH"] = os.pathsep.join(filter(None, (str(work), environment.get("LEAN_PATH"))))
for source in report["inputs"]:
    revision = f"{report['source_commit']}:{source['path']}"
    data = subprocess.check_output(["git", "-C", args.math_work, "show", revision])
    if hashlib.sha256(data).hexdigest() != source["sha256"]:
        raise ValueError(f"Unexpected digest for {source['path']}")
    (work / Path(source["path"]).name).write_bytes(data)


def compile_lean(name):
    start = time.monotonic()
    with (work / f"{name}.log").open("w") as log:
        subprocess.run(["lean", "-j1", "-o", f"{name}.olean", f"{name}.lean"],
                       cwd=work, env=environment, stdout=log, stderr=subprocess.STDOUT, check=True)
    print(f"{name} exit 0 in {time.monotonic()-start:.1f} seconds", flush=True)


for name in ("Phantom", "WindowDefs", "Traversal", "WitnessTable", "Small"):
    compile_lean(name)
region_option = "set_option maxHeartbeats 0 in"
source = (work / "Large.lean").read_text()
header, region_text = source.split(region_option, 1)
region_text, footer = (region_option + region_text).split("end W115Phantom", 1)
regions = re.split(f"(?={region_option})", region_text)[1:]
assert len(regions) == report["large"]["regions"]
for start in range(0, len(regions), 4):
    index = start // 4
    name = f"LargeShard{index:03d}"
    front = header if index == 0 else f"import LargeShard{index-1:03d}\nnamespace W115Phantom\n"
    module = front + "".join(regions[start:start+4]) + "\nend W115Phantom\n"
    if start + 4 >= len(regions):
        module += footer
    (work / f"{name}.lean").write_text(module)
    compile_lean(name)
print((work / "Small.log").read_text(), end="")
print((work / f"{name}.log").read_text(), end="")
