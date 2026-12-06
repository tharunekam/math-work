"""Verify the signed Gram and collision calculations in finite simple graphs."""
from collections import Counter
import json
from math import isqrt


def statistics(rows, bound):
    n = len(rows)
    slack = 4 * bound + 1 - n
    degrees = [2 * row.bit_count() - (n - 1) for row in rows]
    energy = sum(a * a for a in degrees)
    total_deficit = total_gram = square_gram = 0
    agreement = Counter()
    full = (1 << n) - 1
    blues = [full ^ rows[u] ^ (1 << u) for u in range(n)]
    for u, red_u in enumerate(rows):
        for v, red_v in enumerate(rows):
            gram = n - 2 * (red_u ^ red_v).bit_count()
            total_gram += gram
            square_gram += gram * gram
            agreement[(n + gram) // 2] += 1
            if u == v:
                assert gram == n
                continue
            red = bool(red_u & (1 << v))
            same = (red_u & red_v if red else blues[u] & blues[v]).bit_count()
            deficit = bound - 1 - same
            assert deficit >= 0
            predicted = (slack - 3 - degrees[u] - degrees[v] if red else
                         slack + 1 + degrees[u] + degrees[v]) - 4 * deficit
            assert gram == predicted
            total_deficit += deficit
    assert 4 * total_deficit + 3 * energy == n * (n - 1) * slack
    assert total_gram == sum((a - 1) ** 2 for a in degrees)
    assert total_gram <= 2 * (slack + 1) * n ** 2
    assert square_gram <= 32 * (slack + 1) * n ** 3
    if slack == 1:
        assert total_gram <= 2 * n ** 2 and square_gram <= 12 * n ** 3
    q_max = 0
    for q in range(1, n.bit_length() + 1):
        threshold = 16 if slack == 1 else 36 * (slack + 1)
        if threshold * 4 ** q > n:
            break
        collisions = sum(c * a ** q for a, c in agreement.items())
        assert (2 ** q - 1) * collisions < n ** (q + 2)
        q_max = q
    return [n, slack, total_gram, square_gram, q_max]


def paley(p):
    residues = {x * x % p for x in range(1, p)}
    return [sum(1 << v for v in range(p) if (u - v) % p in residues)
            for u in range(p)]


def main():
    rows = []
    for p in range(5, 274):
        if p % 4 != 1 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        graph = paley(p)
        for removed in range(1, min(p // 2, 6)):
            n = p - removed
            trimmed = [row & ((1 << n) - 1) for row in graph[:n]]
            rows.append(statistics(trimmed, (p - 1) // 4))
    print(json.dumps(rows, separators=(",", ":")))


if __name__ == "__main__":
    main()
