"""Second implementation of the finite all-primes weight argument.

Uses recurrence-generated shifts, a prime sieve and cached trial factorization.
Imports no functions from the optimizer or its supplied verifier.
"""
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import gzip
import json
import math

ROOT = Path(__file__).resolve().parents[1]
PACKET = ROOT / "theory/shared-cost-checkpoint"


def primes_up_to(n):
    flags = bytearray([1]) * (n + 1)
    flags[:2] = b"\0\0"
    for q in range(2, math.isqrt(n) + 1):
        if flags[q]:
            flags[q*q::q] = bytes((n - q*q) // q + 1)
    return [q for q in range(2, n + 1) if flags[q]]


def audit():
    data = (PACKET / "weights.json.gz").read_bytes()
    tables = json.loads(gzip.decompress(data))
    assert len(tables) == 210
    limit = 10_000_000
    f = [0, 1]
    while f[-1] <= limit:
        f.append(f[-2] + f[-1])
    c = [1]
    while c[-1] <= limit:
        t = len(c) - 1
        numerator = c[-1] * 2 * (2 * t + 1)
        assert numerator % (t + 2) == 0
        c.append(numerator // (t + 2))
    shifts = {}
    for s in range(2, len(f)):
        for t in range(1, len(c)):
            if f[s] + c[t] <= limit:
                shifts.setdefault(f[s] + c[t], (s, t))
    small = primes_up_to(math.isqrt(limit))

    @lru_cache(None)
    def factors(d):
        assert 0 < d <= limit
        original = d
        answer = []
        product = 1
        for q in small:
            if q*q > d:
                break
            if d % q == 0:
                answer.append(q)
                while d % q == 0:
                    d //= q
                    product *= q
        if d > 1:
            # A residual exceeding one is prime after trial division through
            # its square root; verify independently using the same prime sieve.
            assert all(d % q for q in small if q*q <= d)
            answer.append(d)
            product *= d
        assert product == original
        return tuple(answer)

    rows = []
    max_shift = 0
    max_weight = 0
    for r, entries in enumerate(tables):
        weights = dict(entries)
        assert len(weights) == len(entries) and weights
        cap = (31**1024).bit_length() - 1
        for z, w in weights.items():
            assert z in shifts and math.gcd(r - z, 210) == 1
            assert type(w) is int and 0 < w <= cap
            s, t = shifts[z]
            assert 2 <= s <= 9970369 and 1 <= t <= 9970368
        possible = {p for p in small if p <= 31}
        for a, b in combinations(sorted(weights), 2):
            possible.update(factors(b - a))
        possible -= {2, 3, 5, 7}
        penalty = 0
        for q in possible:
            buckets = defaultdict(int)
            for z, w in weights.items():
                buckets[z % q] += w
            penalty += max(0, max(buckets.values()) - ((q**1024).bit_length() - 1))
        margin = sum(weights.values()) - penalty
        rows.append({"residue": r, "margin_numerator": margin,
                     "max_weight": max(weights.values()), "finite_prime_inventory": len(possible)})
        max_shift = max(max_shift, max(weights))
        max_weight = max(max_weight, max(weights.values()))
    expected = json.loads((PACKET / "verified.json").read_text())
    assert [row["margin_numerator"] for row in rows] == expected["full_bound_numerators_in_residue_order"]
    guarantees = {}
    for bits in map(int, expected["guaranteed_distinct_residuals_for_fresh_radical_at_most_2_to_bits"]):
        guarantees[bits] = min(max(0, (row["margin_numerator"] - bits*1024 + row["max_weight"]-1)//row["max_weight"]) for row in rows)
    assert {str(k): v for k, v in guarantees.items()} == expected["guaranteed_distinct_residuals_for_fresh_radical_at_most_2_to_bits"]
    assert max_shift == 9970365 and max_weight == 4598
    return {"weights_sha256": sha256(data).hexdigest(),
            "independent_implementation": True, "classes": len(rows),
            "minimum_margin_numerator": min(row["margin_numerator"] for row in rows),
            "threshold": max_shift + 3, "scale": 1024,
            "exact_factorizations_checked": factors.cache_info().currsize,
            "guarantees_by_product_bit_bound": guarantees,
            "all_unlisted_primes_handled_by_singleton_weight_cap": True,
            "Lean_verified": False, "full_conjecture_proved": False,
            "class_results": rows}


if __name__ == "__main__":
    result = audit()
    Path(__file__).with_name("shared-cost-independent.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "class_results"}, indent=2))
