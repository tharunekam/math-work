"""Enumerate all minimizing tuples and test adjacent pairs with sieving only up to k."""
from itertools import combinations
from math import isqrt
import json
from pathlib import Path


DIAMETERS = [2, 6, 8, 12, 16, 20, 26, 30, 32, 36, 42, 48, 50, 56,
             60, 66, 70, 76, 80, 84, 90, 94, 100, 110, 114, 120, 126,
             130, 136, 140, 146, 152, 156, 158, 162, 168, 176, 182, 186,
             188, 196, 200, 210, 212]


def primes(n):
    return [p for p in range(2, n + 1)
            if all(p % i for i in range(2, isqrt(p) + 1))]


def shapes(k, width, cutoff=None):
    """All size-k old-admissible tuples in [0,width] containing zero."""
    values = list(range(0, width + 1, 2))
    possible = {(1 << len(values)) - 1}
    for p in primes(k if cutoff is None else cutoff)[1:]:
        rows = [sum(1 << i for i, v in enumerate(values) if v % p == b)
                for b in range(p)]
        after = set()
        for mask in possible:
            if any(not mask & row for row in rows):
                after.add(mask)
                continue
            for row in rows[1:]:
                remaining = mask & ~row
                if remaining.bit_count() >= k:
                    after.add(remaining)
        possible = after
    tuples = set()
    for mask in possible:
        selected = [v for i, v in enumerate(values) if mask >> i & 1]
        assert selected and selected[0] == 0
        tuples.update((0,) + tail for tail in combinations(selected[1:], k - 1))
    return sorted(tuples)


def all_pairs():
    profiles = {k: (h, shapes(k, h)) for k, h in enumerate(DIAMETERS, 2)}
    rows = []
    for k, (h, left) in profiles.items():
        assert not shapes(k, h - 2) and left
        assert all(a[0] == 0 and a[-1] == h for a in left)
        for l, (_, right) in profiles.items():
            if l < k:
                continue
            ps = primes(l)
            prod = len(left) * len(right)
            compatible = sum(all(len({t % p for t in (*a, *(h + v for v in b))}) < p
                                 for p in ps) for a in left for b in right)
            rows.append([k, l, prod, compatible])
    assert len(rows) == 990
    assert sum(not row[3] for row in rows) == 975
    assert all(not r[3] for r in rows if r[0] >= 4)
    return rows


if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    rows = all_pairs()
    assert rows == json.loads((root / "shape-pairs.json").read_text())
    witness = tuple(json.loads((root / "clipped-59.json").read_text())["witness"])
    assert not shapes(59, 298, 30)
    assert witness in shapes(59, 300, 30)
    print("Verified 990 type pairs, 975 exact incompatibilities, and clipped 59-point diameter 300.")
