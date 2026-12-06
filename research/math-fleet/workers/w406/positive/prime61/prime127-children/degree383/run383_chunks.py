"""Reconstruct and independently verify the registered prime-383 source."""
import json
import os
from pathlib import Path
import subprocess
import sys

runner = Path(__file__).resolve().parent
repo, out = [Path(arg).resolve() for arg in sys.argv[1:]]
base = repo / "research/math-fleet/workers"
worker = base / "w406"
numeric = base / "w114/runs/20261205-erdos1052-43-certificate/numerical"
sources = worker / "positive/prime61/bounded-stream/proofs"
inputs = [p for p in sources.glob("*.H3.lean") if p.stat().st_size == 509318]
if len(inputs) != 1:
    raise ValueError("Expected the 509318-byte original complete H3 cursor plan")
original = inputs[0]
out.mkdir(parents=True, exist_ok=True)
parts = out / "383chunks"
parts.mkdir(exist_ok=True)
plan = out / "plan383-128.json"
def python(script, *args, **kwargs):
    return subprocess.run([sys.executable, runner / script, *args], check=True, **kwargs)
python("extract383.py", original, plan)
for start in [0, *range(12, 1599, 32)]:
    finish = 12 if start == 0 else min(start + 32, 1599)
    dest = parts / f"{start:04d}.json"
    tmp = dest.with_suffix(".partial")
    env = {**os.environ, "W406_PRICING_DIRECTORY": str(numeric)}
    subprocess.run(["node", "--max-old-space-size=128", "-r", runner / "bounded_cache.cjs",
                    runner / "refine383.cjs", numeric, original, worker, plan, str(start),
                    str(finish), "80", tmp], check=True, env=env)
    tmp.replace(dest)
python("combine383.py", out)
python("merge_small.py", out / "partition383.json", out / "merged383.json", "80")
target = out / "Prime383.lean"
with (out / "receipt.json").open("w") as stream:
    python("render383.py", original, out / "merged383.json", target, stdout=stream)
with (out / "reopened.json").open("w") as stream:
    python("verify383.py", target, numeric / "47-degree-v2.lean", out / "merged383.json", stdout=stream)
