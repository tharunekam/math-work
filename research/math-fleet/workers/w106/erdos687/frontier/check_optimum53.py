"""Verify both rational witnesses for all frozen length-106 profiles."""
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from pathlib import Path

rows = json.loads(Path(__file__).with_name("optimal53.json").read_text())
assert len(rows) == 15
early = (2, 3, 5)
primes = [p for p in range(7, 54) if all(p % q for q in range(2, p))]
values = {}
for record in rows:
    original = tuple(record["profile"])
    assert original[0] == 0
    for reflect in (False, True):
        profile = tuple((107 - r) % p if reflect else r
                        for p, r in zip(early, original, strict=True))
        assert all(0 <= r < p for p, r in zip(early, profile))
        sites = {n for n in range(1, 107)
                 if all(n % p != r for p, r in zip(early, profile))}
        weights = {107 - n if reflect else n: k for n, k in record["sites"]}
        rowsums = {(p, (107 - r) % p if reflect else r): k for p, r, k in record["rows"]}
        sw = record["site_denominator"]
        rw = record["row_denominator"]
        assert type(sw) is int and type(rw) is int and sw > 0 and rw > 0
        assert set(weights) <= sites and sum(weights.values()) == sw
        assert len(weights) == len(record["sites"]) and len(rowsums) == len(record["rows"])
        assert all(type(k) is int and k > 0 for k in (*weights.values(), *rowsums.values()))
        assert all(p in primes and 0 <= r < p for p, r in rowsums)
        assert all(sum(k for (q, r), k in rowsums.items() if q == p) == rw for p in primes)
        coverage = min(sum(rowsums.get((p, n % p), 0) for p in primes) for n in sites)
        capacity = sum(max(sum(k for n, k in weights.items() if n % p == r)
                           for r in range(p)) for p in primes)
        lower, upper = Fraction(coverage, rw), Fraction(capacity, sw)
        assert lower == upper == Fraction(record["optimum"]) and profile not in values
        values[profile] = lower
assert set(values) == set(product(*map(range, early)))
print("Optimal fractional coverage over all 30 profiles:")
for value, count in sorted(Counter(values.values()).items()):
    print(value, count)
