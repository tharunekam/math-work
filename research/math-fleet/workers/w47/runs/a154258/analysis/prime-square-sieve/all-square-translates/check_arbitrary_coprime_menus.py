"""Replay both the general Fibonacci sieve theorem and an independent concrete row."""
import json
from pathlib import Path
import shutil
import subprocess
import sys

packet, scratch = (Path(v).resolve() for v in sys.argv[1:])
src, build = scratch/"src", scratch/"build"
src.mkdir(parents=True,exist_ok=True)
for name in ("FixedMenuComposite", "GrowingSquareMenu", "FibonacciTwoAdic"):
    shutil.copy2(packet.parent/(name+".lean"),src)
for name in ("PrimeSquareAvoidance", "NonsquareFibonacciOffsets", "ArbitraryCoprimeFibonacci",
             "CoprimeSquareRows", "PrimeSquareNineFibonacci", "SevenRoughExample"):
    shutil.copy2(packet/(name+".lean"),src)
targets = ("PrimeSquareAvoidance", "NonsquareFibonacciOffsets", "ArbitraryCoprimeFibonacci", "SevenRoughExample")
fail = []
for name in targets:
    code = subprocess.run([sys.executable,str(packet/"replay_native.py"),str(src),str(build),name]).returncode
    receipt = build/(name+".receipt.json")
    if code or not receipt.exists():
        fail.append(name)
        continue
    result = json.loads(receipt.read_bytes())
    if result["exit"] or not result["stdout"] or "sorryAx" in result["stdout"]:
        fail.append(name)
    print(result["stdout"],end="",flush=True)
if fail:
    sys.exit("Failed components: "+", ".join(fail))
