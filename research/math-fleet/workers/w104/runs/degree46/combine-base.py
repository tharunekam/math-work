"""Reassemble disjoint Frobenius-orbit shards and independently replay the whole base."""
import csv
from contextlib import ExitStack
from heapq import merge
from pathlib import Path
import subprocess
import sys

root, out = map(Path, sys.argv[1:])
out.mkdir(parents=True, exist_ok=True)
combined = out / "base23.csv"
positives = out / "positive-base23.csv"
with ExitStack() as resources:
    files = [resources.enter_context((root / f"degree23-part-{i}" / "table.csv").open())
             for i in range(12)]
    readers = [csv.DictReader(f) for f in files]
    fields = readers[0].fieldnames
    assert all(reader.fieldnames == fields for reader in readers)
    with combined.open("w", newline="") as target, positives.open("w", newline="") as selected:
        whole = csv.DictWriter(target, fieldnames=fields, lineterminator="\n")
        good = csv.DictWriter(selected, fieldnames=fields, lineterminator="\n")
        whole.writeheader()
        good.writeheader()
        previous = 0
        for row in merge(*readers, key=lambda r: int(r["d"])):
            d = int(row["d"])
            assert d > previous
            previous = d
            whole.writerow(row)
            if row["uniformity_or_lower_bound"] in ("2","4"):
                good.writerow(row)
checker = Path(__file__).resolve().parents[1] / "quadratic-census" / "check_base.py"
subprocess.run([sys.executable, str(checker), "23", "0x21", str(combined)], check=True)
print(positives.read_text(), flush=True)
