"""Regenerate every row of witnesses.csv from the pinned W91 phase archive."""
import argparse
import csv
import hashlib
import importlib.util
from math import gcd
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

parser = argparse.ArgumentParser()
parser.add_argument("lower", type=Path, help="W91 runs/20261205-erdos30/lower at efc9ee8a")
parser.add_argument("output", type=Path)
args = parser.parse_args()
archive = args.lower / "fifth-phases-65536.txt"
raw = archive.read_bytes()
assert hashlib.sha256(raw).hexdigest() == "b03260849bdf5d96adc93365f5652503e65673084cd99d9d6c10edf7dfe5aec1"
spec = importlib.util.spec_from_file_location("field_power", args.lower / "phase-integer-powers/generate_phase_integer_powers.py")
power = importlib.util.module_from_spec(spec)
spec.loader.exec_module(power)
with TemporaryDirectory() as temp:
    work = Path(temp)
    exe = work / "search"
    subprocess.run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                    str(Path(__file__).with_name("search.cpp")), "-o", str(exe)], check=True)
    csv_path = work / "prime.csv"
    result = subprocess.run([str(exe), str(archive), "100", "1026", "3", "15000", str(csv_path)])
    assert result.returncode in (0, 1)
    with csv_path.open() as f:
        records = {int(r["m"]): tuple(map(int, r.values())) for r in csv.DictReader(f)}
missing = set(range(100, 1027)) - records.keys()
assert missing == {114, 115, 116}
row = next(list(map(int, l.split())) for l in raw.splitlines() if l.split()[0] == b"121")
q = row[0]
_, hits = power.recover(row)
mod = q*q-1
for d in range(1, mod//2+1):
    if gcd(d,mod) != 1:
        continue
    a = sorted(x*d % mod for x in hits)
    both = a + [x+mod for x in a]
    for m in sorted(missing):
        width, start = min((both[j+m-1]-both[j]+1,j) for j in range(q))
        if width <= (m-3)**2:
            records[m] = (m,q,d,start,width)
            missing.remove(m)
    if not missing:
        break
assert not missing
with args.output.open("w", newline="") as f:
    writer=csv.writer(f, lineterminator="\n")
    writer.writerow(["m", "q", "d", "start", "width"])
    writer.writerows(records[m] for m in range(100, 1027))
