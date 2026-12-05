"""Independently aggregate every required base exponent and verify residual witnesses."""
import csv
import json
from pathlib import Path
import subprocess
import sys

root, out = map(Path, sys.argv[1:])
out.mkdir(parents=True, exist_ok=True)
here = Path(__file__).resolve().parent
src = here.parent / "quadratic-census"
with (here / "base22.csv").open() as file:
    required = {int(r['d']) for r in csv.DictReader(file)}
assert len(required) == 21
covered = set()
total = 0
survivors = []
for index in range(7):
    shard = root / f"degree44-shard-{index}"
    report = json.loads((shard / "stream-result.json").read_text())
    with (shard / "base.csv").open() as file:
        bases = {int(r['d']) for r in csv.DictReader(file)}
    assert len(bases)==3 and covered.isdisjoint(bases)
    assert set(map(int,report['counts_per_base'])).issubset(bases)
    covered.update(bases)
    total += report['normalized_rows']
    with (shard / "survivors.csv").open() as file:
        reader = csv.DictReader(file)
        headers = reader.fieldnames
        survivors.extend(reader)
assert covered == required
with (out / "survivors.csv").open("w") as file:
    writer = csv.DictWriter(file, fieldnames=headers, lineterminator="\n")
    writer.writeheader()
    writer.writerows(survivors)
with (out / "residual.tsv").open('w') as file:
    subprocess.run([sys.executable, str(src / "nonstandard.py"), "22", str(out / "survivors.csv")], stdout=file, check=True)
print(f"projected_orbits={total} two_slice_survivors={len(survivors)}", flush=True)
subprocess.run(["c++", "-O3", "-std=c++17", str(src / "norm_collision.cpp"), "-o", str(out / "norm_collision")], check=True)
with (out / "final.csv").open("w") as file:
    subprocess.run([str((out / "norm_collision").resolve()), "22", "0x3", str(out / "residual.tsv")], stdout=file, check=True)
subprocess.run([sys.executable, str(src / "check_final.py"), "22", "0x3", str(out / "residual.tsv"), str(out / "final.csv")], check=True)
