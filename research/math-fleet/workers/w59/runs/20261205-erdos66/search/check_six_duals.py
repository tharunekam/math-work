"""Verify exact H4382 six-deletion obstruction trees using only Python integers.

Usage: python check_six_duals.py horizon-4382.json survivors.tsv duals.json.gz
The first two inputs are bound to their hashes from the exhaustive screen.
"""
import gzip
import hashlib
import json
import sys
from collections import Counter
from math import isqrt
from pathlib import Path


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def bounds(n):
    k = (n + 1).bit_length() - 1
    radius = 1 + isqrt(k - 1)
    return 2 * (k - radius), 2 * (k + radius)


def check_tree(node, fixed, base, free, rows, intervals):
    if "split" in node:
        assert set(node) >= {"split", "zero", "one"}
        x = node["split"]
        assert type(x) is int and x in free and x not in fixed
        return sum(check_tree(node[side], {**fixed, x: value}, base, free, rows, intervals)
                   for side, value in (("zero", 0), ("one", 1)))
    coefficients = dict.fromkeys(free, 0)
    rhs = 0
    for kind, n, weight in node["certificate"]:
        assert type(n) is int and type(weight) is int and weight > 0
        if kind in ("min", "max"):
            assert n in free
            sign = 1 if kind == "max" else -1
            coefficients[n] += sign * weight
            rhs += sign * weight * fixed.get(n, int(kind == "max"))
        else:
            assert kind in ("ceiling", "floor") and n in intervals
            ceiling = kind == "ceiling"
            sign = 1 if ceiling else -1
            bound = intervals[n][int(ceiling)]
            rhs += weight * ((sign * (bound - rows[n])) // 2)
            for x in free:
                if n - x in base:
                    coefficients[x] += sign * weight
    assert rhs == node["rhs"] and rhs < 0 and all(c == 0 for c in coefficients.values())
    return 1


def main():
    if sys.flags.optimize:
        raise RuntimeError("run without -O to enable all checks")
    donor_file, seed_file, certificates = map(Path, sys.argv[1:])
    assert digest(donor_file) == "db3db915742f778658770dbd13527932908fa90de2734c62a1fb78c179a7f447"
    assert digest(seed_file) == "a6e67abb13026d5279ee1ede1dd2f2cdfea88d217d11dae59f90859737b7198b"
    original = json.loads(donor_file.read_text())
    h, donor = original["horizon"], set(original["elements"])
    assert h == 4382 and len(donor) == len(original["elements"]) == 346
    assert all(type(x) is int and 0 <= x < h for x in donor)
    seeds = {}
    for line in seed_file.read_text().splitlines():
        *deleted, size = map(int, line.split())
        key = tuple(deleted)
        assert list(key) == sorted(set(key)) and len(key) == 6
        assert set(key) <= donor and key not in seeds
        seeds[key] = size
    cases = json.loads(gzip.decompress(certificates.read_bytes()))
    assert len(seeds) == len(cases) == 1530
    intervals = {n: bounds(n) for n in range(64, h + 1)}
    leaves = direct = 0
    minimum, maximum = h, 0
    for case in cases:
        key = tuple(case["deleted"])
        expected = seeds.pop(key)
        base = donor.difference(key)
        rows = Counter(x + y for x in base for y in base if x + y <= h)
        assert all(rows[n] <= hi for n, (_, hi) in intervals.items())
        free = set()
        for x in range(h):
            if x in donor:
                continue
            if 2 * x in intervals and rows[2*x] + 1 > intervals[2*x][1]:
                continue
            if all(rows[n] + 2 <= intervals[n][1]
                   for y in base if 64 <= (n := x + y) <= h):
                free.add(x)
        assert len(free) == case["eligible"] == expected and 2 * min(free) > h
        assert all(rows[n] + 2 * sum(n - x in base for x in free) >= lo
                   for n, (lo, _) in intervals.items() if rows[n] < lo)
        minimum, maximum = min(minimum, min(free)), max(maximum, len(free))
        leaves += check_tree(case, {}, base, free, rows, intervals)
        direct += "split" not in case
    assert not seeds
    print(f"verified all {len(cases)} maximal survivors: {direct} direct integer duals, "
          f"{len(cases)-direct} split trees, {leaves} exact contradictory leaves")
    print(f"minimum eligible coordinate {minimum}, maximum eligible count {maximum}")
    print(f"compressed certificate SHA256 {digest(certificates)}")


if __name__ == "__main__":
    main()
