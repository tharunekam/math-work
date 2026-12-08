"""Replay both exhaustive algorithms and the 36 finite Tutte barriers."""
import json
import os
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
records = json.loads((here / "exclusions.json").read_text())
data = "".join(",".join(map(str, row["masks"])) + "\n" for row in records)

def components(masks, deleted):
    remaining = set(range(12)) - set(deleted)
    odd = []
    while remaining:
        component = {min(remaining)}
        while True:
            reached = set(component)
            for mask in masks:
                if any(mask & (1 << v) for v in component):
                    reached.update(v for v in remaining if mask & (1 << v))
            if reached == component:
                break
            component = reached
        remaining.difference_update(component)
        if len(component) % 2:
            odd.append(sorted(component))
    return odd

assert len(records) == 61 and len({row["index"] for row in records}) == 61
barriers = 0
for row in records:
    if row["shadowMatchings"] == 0:
        barrier = row["tutteBarrier"]
        odd = components(row["masks"], barrier["removed"])
        assert odd == barrier["oddComponents"] and len(odd) > len(barrier["removed"])
        barriers += 1
assert barriers == 36

with TemporaryDirectory() as temporary:
    compiler = os.environ.get("CXX", "c++")
    for program in ("cyclic-exhaustive", "independent-cyclic-exclusions"):
        exe = Path(temporary) / program
        run([compiler, "-O3", "-std=c++20", here / (program + ".cpp"), "-o", exe], check=True)
        stdout = run([exe], input=data, capture_output=True, text=True, check=True).stdout
        lines = stdout.splitlines()
        assert len(lines) == len(records)
        for index, (line, row) in enumerate(zip(lines, records)):
            digits = list(map(int, line.split()))
            assert row["normalizedRelabelings"] == 3840 * row["shadowMatchings"]
            if program == "cyclic-exhaustive":
                assert digits == [0, row["shadowMatchings"], row["normalizedRelabelings"]]
            else:
                assert digits == [index, 0, row["normalizedRelabelings"]]
        print(program, "reproduced all 61 exclusions", flush=True)
assert sum(row["shadowMatchings"] for row in records) == 1170
assert sum(row["normalizedRelabelings"] for row in records) == 4492800
print("36 Tutte barriers and 4,492,800 normalized labelings verified")
