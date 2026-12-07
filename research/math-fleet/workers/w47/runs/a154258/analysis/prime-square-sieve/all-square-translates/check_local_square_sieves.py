"""Replay independent local sieve bounds and index-box theorems against pinned Lean + Mathlib."""
import json
from pathlib import Path
import shutil
import subprocess
import sys

packet, scratch = (Path(v).resolve() for v in sys.argv[1:])
src, build = scratch / "src", scratch / "build"
src.mkdir(parents=True, exist_ok=True)
build.mkdir(parents=True, exist_ok=True)
targets = ("PrimeSquarePrimorial", "PrimeSquareEightFibonacci", "PrimeSquareNineFibonacci",
           "PrimeSquareTwentyCover", "PrimeSquareTwentyOptimal")
for name in ("CoprimeSquareRows", "PrimeSquareEightOffsets", *targets):
    shutil.copy2(packet / (name + ".lean"), src)
failures = []
for name in targets:
    result = subprocess.run([sys.executable, str(packet / "replay_native.py"), str(src), str(build), name])
    receipt = build / (name + ".receipt.json")
    if result.returncode or not receipt.exists():
        failures.append(name)
        continue
    verdict = json.loads(receipt.read_bytes())
    if verdict["exit"] or not verdict["stdout"] or "sorryAx" in verdict["stdout"]:
        failures.append(name)
    print(verdict["stdout"], end="", flush=True)
if failures:
    sys.exit("Failed components: " + ", ".join(failures))
