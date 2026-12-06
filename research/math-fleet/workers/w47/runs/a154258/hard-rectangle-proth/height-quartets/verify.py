"""Check the common prime, four positive witnesses, and every smaller index rectangle."""
from math import gcd, isqrt, prod
import json
from pathlib import Path

rows = json.loads(Path(__file__).with_name("certificates.json").read_text())
for row in rows:
    k = row["k"]
    p, n = int(row["p"]), int(row["first_input"])
    b, e, a = int(row["odd_multiplier"]), row["exponent"], int(row["proth_base"])
    assert 0 < b < (1 << e) and b % 2 == 1 and p == b * (1 << e) + 1
    assert pow(a, (p - 1) // 2, p) == p - 1
    fib = [0, 1]
    while len(fib) <= 2 * k:
        fib.append(fib[-1] + fib[-2])
    assert n == p + fib[k] ** 2 and k >= 5 and k % 3 != 0
    M = int(row["cover_modulus"])
    factors = [v[0] for v in row["cover"]]
    assert len(factors) == len(set(factors)) and prod(factors) == M
    for q, r, hits in row["cover"]:
        assert q >= 3 and all(q % v for v in range(2, isqrt(q) + 1))
        assert hits > 0 and 0 < r < q and p % q == r
    residue = p % M
    assert residue == int(row["prime_residue"])
    heights = [2 * k - 2, k, k, k]
    assert heights == row["least_max_indices"]
    counts, odd_counts = [], []
    for j, (s, t) in enumerate([(2*k-2, k-2), (2, k), (3, k), (4, k)]):
        assert (fib[s] % 2 or fib[t] % 2) and n + j == p + fib[s] + fib[t] ** 2
        K = heights[j] - 1
        assert n + j - fib[K] - fib[K] ** 2 > M > 2
        total = odd = 0
        for u in range(2, K+1):
            for v in range(2, K+1):
                if not (fib[u] % 2 or fib[v] % 2):
                    continue
                total += 1
                delta = fib[k] ** 2 + j - fib[u] - fib[v] ** 2
                if (p + delta) % 2:
                    odd += 1
                    assert gcd(M, residue + delta) > 1
        counts.append(total)
        odd_counts.append(odd)
    assert counts == row["eligible_earlier_pairs"]
    assert odd_counts == row["odd_earlier_residuals"]
    print(f"k={k} heights={heights} prime_digits={len(str(p))} "
          f"eligible_pairs={sum(counts)} odd_residuals={sum(odd_counts)}")
