"""Replay the 27 published A354457 rows using exact integer arithmetic.

Run python check_full_table.py [b354457.txt]. Each printed JSON row includes
the certified minimum and explicit equal-product sides. The recursion used in
check_small_minima enumerates every increasing set with product at most m².
"""
import argparse
import hashlib
import json
from math import prod
from pathlib import Path

from check_small_minima import square_minimum
from partition_witnesses import balanced_split

TABLE_SHA256 = "e08355549afa4f2dde7777c5ae409b6670076b0ffd8dacbee4c870b3165e7beb"


def table_bounds(raw):
    assert hashlib.sha256(raw).hexdigest() == TABLE_SHA256
    rows = [tuple(map(int, s.split())) for s in raw.decode().splitlines()
            if s.strip() and not s.lstrip().startswith("#")]
    assert [n for n, _ in rows] == list(range(2, 29))
    return dict(rows)


def certify(row, bound):
    n = row["n"]
    root = row["minimum_square_root"]
    witness = list(row["square_witness"])
    assert root == bound and row["sets_examined"] > 0
    assert witness == sorted(set(witness)) and len(witness) == 2*n
    assert min(witness) > 0 and prod(witness) == root**2
    sides = balanced_split(witness, n, root)
    assert sides is not None, (n, witness)
    left, right = sides
    assert len(left) == len(right) == n and sorted(left + right) == witness
    assert prod(left) == prod(right) == root
    return {"n": n, "minimum": str(root), "sets_examined": row["sets_examined"],
            "left": left, "right": right}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", nargs="?", type=Path,
                        default=Path(__file__).with_name("b354457.txt"))
    args = parser.parse_args()
    for n, bound in table_bounds(args.table.read_bytes()).items():
        record = certify(square_minimum(n, bound), bound)
        print(json.dumps(record), flush=True)


if __name__ == "__main__":
    main()
