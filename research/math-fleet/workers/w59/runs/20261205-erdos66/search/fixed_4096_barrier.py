"""Verify the maximal unchanged extension of the SHA-pinned horizon-4096 witness."""
import argparse
import hashlib
import json
import math
from pathlib import Path

from packed_check import verify


def interval(n):
    level = (n + 1).bit_length() - 1
    radius = 2 * (1 + math.isqrt(level - 1))
    return 2 * level - radius, 2 * level + radius


def check(witness, receipt):
    verify(witness)
    data = json.loads(witness.read_text())
    proof = json.loads(receipt.read_text())
    assert hashlib.sha256(witness.read_bytes()).hexdigest() == proof['witness_sha256']
    h = data['horizon']
    assert h == proof['frozen_below']
    elements = set(data['elements'])
    n = proof['obstruction_row']
    assert h <= n < 2 * h
    rows = []
    for m in range(h, n):
        count = sum(m - x in elements for x in elements)
        lower, upper = interval(m)
        assert lower <= count <= upper
        rows.append([m, count])
    assert rows == proof['unchanged_extension_rows']
    old = sorted([x, n - x] for x in elements if x <= n - x and n - x in elements)
    # Two entries at least h cannot sum to n. For a new entry y, its only
    # possible partner is n-y, whose membership has already been fixed.
    new = sorted([x, n - x] for x in elements if n - x >= h)
    assert old == proof['old_unordered_pairs']
    assert new == proof['possible_new_unordered_pairs']
    high = sum(1 if x == y else 2 for x, y in old + new)
    assert list(interval(n)) == proof['required_count']
    assert high == proof['maximum_ordered_count'] and high < interval(n)[0]
    print(f'Frozen prefix can reach horizon {n}. Row {n} has maximum {high} '
          f'ordered pairs and requires at least {interval(n)[0]}.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('witness', type=Path)
    parser.add_argument('receipt', type=Path)
    args = parser.parse_args()
    check(args.witness, args.receipt)
