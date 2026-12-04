"""Exhaust the integer residue implication and selected-progression bounds on finite domains."""
import json
from math import comb, factorial, gcd, isqrt, lcm, prod


def prime(value):
    return value >= 2 and all(value % d for d in range(2, isqrt(value) + 1))


rectangles = witnesses = progression_count = intervals = individual_transfers = 0
for k in range(1, 65):
    for p in range(2 * k + 1, 3 * k + 1):
        if not prime(p):
            continue
        # Every pair of residues behind the fixed rectangle at this prime.
        for j in range(1, p):
            if not p < 8 * j < 2 * p:
                continue
            for i in range(1, p):
                if 5 * p < 8 * i < 6 * p:
                    assert 1 <= j <= k < i < p
                    witnesses += 1
        rectangles += 1

for k in range(2, 22):
    for u in range(1, 8):
        for v in range(1, 8):
            if gcd(u, v) != 1 or u == 1 and v != 1:
                continue
            for n in range(0, 50, 3):
                for m in [n + k, n + 2 * k + 1, 4 * n + 3 * k]:
                    later = [b for b in range(m + 1, m + k + 1) if u == 1 or b % u == 1]
                    if not later:
                        continue
                    chosen = lcm(*later)
                    excess = prod(later) // chosen
                    assert factorial(len(later) - 1) % excess == 0
                    assert chosen * k ** len(later) > m ** len(later)
                    progression_count += 1
                    D = v * m - u * n
                    lo, hi = D + v - u * k, D + v * k - u
                    S = hi - lo + 1
                    assert S == (u + v) * (k - 1) + 1
                    projected = lcm(*(abs(i) for i in range(lo, hi + 1) if i))
                    lam = lcm(*range(1, S + 1))
                    if lo <= 0 <= hi:
                        assert lam % projected == 0
                    else:
                        assert lam * comb(max(abs(lo), abs(hi)), S) % projected == 0
                    shared = gcd(chosen, lcm(*range(n + 1, n + k + 1)))
                    assert projected % shared == 0
                    individual_transfers += shared > 1
                    intervals += 1
print(json.dumps(dict(prime_intervals=rectangles, rectangle_residue_pairs=witnesses,
                      progressions=progression_count, projected_intervals=intervals,
                      nonunit_transfers=individual_transfers), sort_keys=True))
