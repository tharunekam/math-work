#!/usr/bin/env python3
"""Verify periodic whole-horizontal-line certificates from their integer data."""
import json
import math
from pathlib import Path


def divisors(n):
    return [a for a in range(1, n + 1) if n % a == 0]


def verify(case):
    K, D, u = (case[name] for name in ("horizontal_period", "vertical_period", "shear"))
    A, m = int(case["modulus"]), int(case["multiplier"])
    rows = case["rows"]
    assert 0 <= u < K and K > 0 and D > 0
    assert 1 <= m < A and m % 6 == 1
    assert A == 6 * math.prod(p for p, _, _ in rows)
    seen = 6
    for p, e, r in rows:
        assert 1 < p <= m and math.gcd(seen, p) == 1
        seen *= p
        assert 0 <= r < e and K % e == 0
        assert pow(2, e, p) == 1 and pow(3, D, p) == pow(2, u, p)
        assert (m * pow(2, r, p) + 1) % p == 0
    assert all(any(k % e == r for _, e, r in rows) for k in range(K))

    # All working vertical increments form a subgroup of Z: inverses exist
    # because 2 and 3 are units. The smallest positive increment divides D.
    for d in divisors(D)[:-1]:
        targets = [pow(3, d, p) for p, _, _ in rows]
        assert not any(all(pow(2, shift % e, p) == target
                           for (p, e, _), target in zip(rows, targets))
                       for shift in range(K))
    return f"{len(rows)} divisors; all {K} horizontal residues; minimum common shear D={D}, u={u}"


if __name__ == "__main__":
    path = Path(__file__).with_name("packages.json")
    for case in json.loads(path.read_text()):
        print(verify(case))
