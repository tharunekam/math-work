"""Bracket the largest coverable odd half-width for rank 44."""
from pathlib import Path
import os
import subprocess
import time

output = Path(os.environ["RUNNER_TEMP"]) / "rank44"
output.mkdir(exist_ok=True)
binary = output / "search"
subprocess.run(["g++", "-std=c++17", "-O3", "-march=native", "-fopenmp",
                "-Wall", "-Wextra", "-Werror", "search.cpp", "-o", binary], check=True)
lo, hi = 307, 319
tried = set()
for iteration in range(7):
    if lo >= hi:
        break
    width = (lo + hi + 1) // 2
    if width in tried:
        candidates = [i for i in range(hi, lo, -1) if i not in tried]
        if not candidates:
            break
        width = candidates[0]
    tried.add(width)
    start = time.monotonic()
    run = subprocess.run([binary, str(width), "4000000", output / f"width-{width}.txt"],
                         text=True, capture_output=True, check=True)
    verdict, tested_width, nodes, phases = run.stdout.strip().split()
    assert int(tested_width) == width and int(phases) == 578
    if verdict == "EXCLUDED":
        hi = width - 1
    elif verdict == "WITNESS":
        lo = width
    else:
        assert verdict == "PARTIAL"
    print(f"RANK44 {verdict} width={width} nodes={nodes} bounds={2*lo+2},{2*hi+2} "
          f"seconds={time.monotonic()-start:.1f}", flush=True)
    with (output / "bracket.log").open("a") as log:
        print(verdict, width, nodes, lo, hi, file=log)
