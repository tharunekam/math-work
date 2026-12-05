"""Verify exact duals for all 84 H4382 five-deletion maximal-superset survivors."""
import argparse
import csv
import hashlib
import json
from math import isqrt
from pathlib import Path
import sys

from verify_three_duals import check_case


def main():
    root = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("donor", type=Path, nargs="?", default=root / "4382.in")
    parser.add_argument("seeds", type=Path, nargs="?", default=root / "five-maximal-survivors.tsv")
    parser.add_argument("certificates", type=Path, nargs="?", default=root / "five-survivor-duals.json")
    args = parser.parse_args()
    if sys.flags.optimize:
        raise RuntimeError("run without -O to enable all certificate checks")
    assert hashlib.sha256(args.donor.read_bytes()).hexdigest() == "c64c92c57678757e6ebcf25df0c8b3405fc3f3682572528ef6a1e9fed1352bb0"
    H, size, *points = map(int, args.donor.read_text().split())
    donor = set(points)
    assert H == 4382 and size == len(donor) == len(points) and all(0 <= x < H for x in donor)
    low, high = {}, {}
    for n in range(64, H + 1):
        k = (n + 1).bit_length() - 1
        r = 1 + isqrt(k - 1)
        low[n], high[n] = 2 * (k-r), 2 * (k+r)
    with args.seeds.open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    seeds = {tuple(int(row[f"d{i}"]) for i in range(1, 6)): int(row["eligible_insertions"])
             for row in rows}
    certificates = json.loads(args.certificates.read_text())
    assert len(certificates) == len(seeds) == len(rows) == 84
    for item in certificates:
        key = check_case(donor, H, low, high, item, expected_deletions=5)
        assert item["eligible"] == seeds.pop(key)
    assert not seeds
    print("84 exact five-deletion duals verified against all maximal-superset survivors, exit 0")


if __name__ == "__main__":
    main()
