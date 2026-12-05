"""Produce one of seven disjoint degree-44 certificate streams."""
import csv
from pathlib import Path
import shutil
import subprocess
import sys

index, out = int(sys.argv[1]), Path(sys.argv[2]).resolve()
if index not in range(7):
    raise ValueError("shard index must be between zero and six")
out.mkdir(parents=True, exist_ok=True)
here = Path(__file__).resolve().parent
src = here.parent / "quadratic-census"
with (here / "base22.csv").open() as base:
    reader = csv.reader(base)
    header, rows = next(reader), list(reader)
assert len(rows) == 21
with (out / "base.csv").open("w") as selected:
    writer = csv.writer(selected, lineterminator="\n")
    writer.writerow(header)
    writer.writerows(rows[3*index:3*index+3])
for name in ("two_slice", "replay"):
    subprocess.run(["c++", "-O3", "-std=c++17", str(src / (name + ".cpp")), "-o", str(out / name)], check=True)
subprocess.run([sys.executable, str(src / "stream_projection.py"), "22", "0x3", "auto",
                str(out / "base.csv"), str(out / "two_slice"), str(out / "replay"), str(out),
                "--projection", "4", str(here / "base4.csv")], check=True)
