"""Audit the mask-component constructor and compare its 119 second-priority outputs."""
from pathlib import Path
import json
import os
import re
import runpy
import subprocess
import sys

here = Path(__file__).resolve().parent
root = Path("research/lefttosolve/Erdos19.erdos_19")
worker = Path("worker/research/math-fleet/workers/w9061618/research")
original = Path("palette") / root / "two-pass-palette"
checker = Path("checker") / root / "complete-palette-verification/complete-palette.py"
out = Path("receipts")
out.mkdir()
compile_module = runpy.run_path(str(checker))["compile_module"]
kernel = Path(os.environ["KERNEL"]).resolve()
records = {}

def visit(name):
    if name in records:
        return
    source = next(folder / (name + ".lean") for folder in [here,original,worker]
                  if (folder / (name + ".lean")).is_file())
    code = source.read_bytes()
    assert not re.search(rb"\b(?:sorry|sorryAx|admit|axiom|native_decide)\b", code)
    for dep in re.findall(rb"(?m)^import (E19\w+)\s*$", code):
        visit(dep.decode("ascii"))
    (out / (name + ".lean")).write_bytes(code)
    records[name] = compile_module(kernel,out,out,name)

visit("E19KempePalette")
samples = json.loads((here / "119-second-priority.json").read_bytes())
chunk = int(sys.argv[1])
assert len(samples) == 119 and 0 <= chunk < 4
name = f"E19KempeExact{chunk}"
lines = ["import E19KempePalette", f"namespace {name}"]
declarations = []
for i, row in enumerate(samples):
    if i % 4 != chunk:
        continue
    xs = json.dumps(row["rows"], separators=(",",":"))
    theorem = f"card{row['rank']}index{row['index']}"
    lines.extend(["set_option maxRecDepth 120000 in", "set_option maxHeartbeats 0 in",
                  f"theorem {theorem} : E19KempePalette.generate (E19TwoPassGreedy.ordered {xs}) =",
                  f"    some {row['code']} := by decide +kernel"])
    declarations.append(f"#print axioms {name}.{theorem}")
lines.extend(["end " + name, *declarations])
(out / (name + ".lean")).write_text("\n".join(lines)+"\n")
records[name] = compile_module(kernel,out,out,name)
report = {"revision":os.environ["GITHUB_SHA"],"compiler":subprocess.check_output([str(kernel),"--version"],text=True).strip(),"chunk":chunk,"modules":records}
(out / "receipt.json").write_text(json.dumps(report,indent=2)+"\n")
