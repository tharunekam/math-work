"""Exact pair-line census of the integer representatives of the modular conics."""

import json
from collections import Counter
from itertools import combinations
from math import gcd

from test_odd_conics import odd_primes_upto


def census(p):
    points = [(x, (x * x + d) % p) for x in range(p) for d in (0, 1)]
    pair_counts = Counter()
    for (x, y), (u, v) in combinations(points, 2):
        a, b = u - x, v - y
        g = gcd(a, b)
        a, b = a // g, b // g
        if a < 0 or (not a and b < 0):
            a, b = -a, -b
        pair_counts[a, b, a * y - b * x] += 1
    counts = Counter(pair_counts.values())
    assert set(counts) <= {1, 3, 6}
    assert counts[1] + 3 * counts[3] + 6 * counts[6] == p * (2 * p - 1)
    sign = 1 if p % 4 == 1 else -1
    finite_four = p * (p - 4 - sign) // 4
    assert counts[6] <= finite_four
    return {"p": p, "t2_real": counts[1], "t3_real": counts[3], "t4_real": counts[6],
            "t4_mod_p": finite_four}


if __name__ == "__main__":
    results = [census(p) for p in odd_primes_upto(251)]
    print(json.dumps({"scope": "Exact real lines in the standard integer representatives.",
                      "pairs": sum(r["p"] * (2 * r["p"] - 1) for r in results),
                      "cases": results}, indent=2))
