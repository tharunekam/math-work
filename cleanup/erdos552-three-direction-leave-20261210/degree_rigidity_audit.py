"""Exact arithmetic regression of DEGREE-RIGIDITY.md (not graph existence)."""
from collections import Counter
from math import isqrt
import json

N = 10000
counts = Counter()
examples = []
primes = [p for p in range(3, N + 1, 2)
          if all(p % d for d in range(3, isqrt(p) + 1, 2))]
for p in primes:
    q = p
    while q <= N:
        if q < 5:
            q *= p
            continue
        counts["field_orders"] += 1
        for k in range(4, q, 2):
            counts["degrees"] += 1
            if k * (k - 1) % (q - 1):
                continue
            counts["degree_compatible"] += 1
            d = q + 1 - k * (k - 1) // (q - 1)
            m = k - 1 + d
            E = m - q
            assert 1 <= d <= q + 1
            assert (q - 1) * E == k * (q - k)
            assert 0 < 3 * E < q
            r, s = isqrt(E), isqrt(m)
            roots = [t for t, x in [(r, E), (s, m)] if t > 0 and t*t == x]
            assert len(roots) <= 1
            if not roots:
                counts["no_positive_square"] += 1
                continue
            if k % (2 * roots[0]):
                counts["trace_divisibility_excluded"] += 1
                continue
            counts["trace_screen_survivors"] += 1
            if r*r == E:
                assert k == q - 1 and d == 3
                counts["lower_square_survivors"] += 1
            else:
                assert s*s == m and k % p == 0 and s % p == 0
                counts["upper_square_survivors"] += 1
            if k % p:
                assert k == q - 1
                counts["characteristic_coprime_survivors"] += 1
            else:
                counts["characteristic_divisible_survivors"] += 1
                if len(examples) < 10:
                    examples.append((p, q, k, d, E, m, roots))
        q *= p
print(json.dumps({"limit": N, "counts": dict(sorted(counts.items())),
                  "characteristic_divisible_examples": examples,
                  "all_assertions_passed": True}, indent=2))
