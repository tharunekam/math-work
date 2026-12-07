"""Compare the complete outputs of the three exact decimal/5-adic computations."""
import csv
import json
from pathlib import Path

root = Path(__file__).resolve().parent
density = json.loads((root / "joint-density.json").read_bytes())
tails = [list(map(int, line.split())) for line in (root / "tail-18.txt").read_text().splitlines()]
assert density["precision"] == 18 and density["every_length_at_least"] == 178
assert density["state_counts_at_precision"] == tails and len(tails) == 32
with (root / "joint_counts.csv").open() as f:
    brute = list(csv.DictReader(f))
assert len(brute) == 10
for computed, row in zip(density["table"], brute):
    assert all(computed[key] == int(row[key]) for key in ("digits", "all_accepted", "joint_accepted"))
print("All 32 transfer rows and ten complete modular censuses agree.")
