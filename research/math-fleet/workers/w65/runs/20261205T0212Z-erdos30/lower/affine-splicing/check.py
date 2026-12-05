"""Replay finite examples of the two-piece affine Sidon packing bound."""

from collections import Counter
from itertools import combinations, product
from functools import reduce
from math import gcd, isqrt, lcm
import json


def differences(marks):
    return [y - x for x, y in combinations(marks, 2)]


def sources(marks, n):
    """All integer contractions whose inverse fits n sites, up to translation."""
    g = reduce(gcd, differences(marks))
    for scale in range(1, g + 1):
        if g % scale == 0:
            source = [(x - marks[0]) // scale for x in marks]
            if source[-1] < n:
                yield scale, source


def quotients(source, modulus):
    rows = {}
    for x in source:
        rows.setdefault(x % modulus, []).append(x // modulus)
    return list(rows.values())


def check_windows(n, a, b, qa, qb, rows, t):
    actual = Counter(d for row in rows for d in differences(row))
    assert max(actual.values(), default=0) <= 1
    total_squares = 0
    for row in rows:
        counts = Counter(z for x in row for z in range(x, x + t))
        total_squares += sum(c * c for c in counts.values())
    identity = t * (a + b) + 2 * sum(max(t - d, 0) for d in actual)
    assert total_squares == identity <= t * (t + a + b - 1)
    da, db = n + qa * t - 1, n + qb * t - 1
    assert t * (a * a * db + b * b * da) <= (t + a + b - 1) * da * db


def small_exhaustive():
    # The normalized global minimum is zero. Each ordered bipartition
    # has at least two marks in each part. Mirroring a piece permutes short
    # differences, which are the only data used by this test.
    stats = []
    for m, big_sites in [(2, 15), (3, 16)]:
        n = m * m
        assert big_sites <= 4 * n
        counts = Counter()
        coprime_scales = set()
        k = 4
        while k * (k - 1) // 2 <= big_sites - 1:
            for tail in combinations(range(1, big_sites), k - 1):
                marks = (0,) + tail
                d = differences(marks)
                if len(set(d)) != len(d):
                    continue
                counts["global_rulers"] += 1
                for mask in range(1 << k):
                    if not 2 <= mask.bit_count() <= k - 2:
                        continue
                    a = [x for i, x in enumerate(marks) if (mask >> i) & 1]
                    b = [x for i, x in enumerate(marks) if not (mask >> i) & 1]
                    for (u, aa), (v, bb) in product(sources(a, n), sources(b, n)):
                        common = lcm(u, v)
                        qa, qb = common // u, common // v
                        rows = quotients(aa, qa) + quotients(bb, qb)
                        counts["admissible_scaled_bipartitions"] += 1
                        if qa != qb:
                            counts["unequal_scales"] += 1
                        coprime_scales.add((qa, qb))
                        for t in (1, 2, 3, 5, 8):
                            check_windows(n, len(a), len(b), qa, qb, rows, t)
                            counts["window_identities_and_bounds"] += 1
            k += 1
        stats.append(dict(m=m, big_sites=big_sites, distinct_reduced_scale_pairs=len(coprime_scales), **counts))
    return stats


def one_scale_bound(m, Q):
    # A conservative finite bound using only binom(k,2)<=N-1 in each
    # piece. Cauchy gives K^2<=2*(N+Q*t-1)*(t+K-1)/t. The maximum
    # K satisfying this necessary inequality is computed with integers.
    n = m * m
    single = (1 + isqrt(1 + 8 * (n - 1))) // 2
    K0 = 2 * single
    # Minimizes the product when K is replaced by its initial upper bound.
    t = max(1, isqrt((n - 1) * (K0 - 1) // Q))
    D = n + Q * t - 1
    upper = (2 * D + isqrt(4 * D * D + 8 * t * D * (t - 1))) // (2 * t)
    assert upper * upper * t <= 2 * D * (t + upper - 1)
    assert (upper + 1) ** 2 * t > 2 * D * (t + upper)
    return dict(m=m, reduced_scale_bound=Q, window=t, total_marks_upper_bound=upper,
                deficit_against_two_m=2 * m - upper)


def all_slopes_bound(m):
    assert m >= 6
    small_piece = m // 3 + (m + isqrt(m) + 1)
    balanced = one_scale_bound(m, 144)["total_marks_upper_bound"]
    upper = max(small_piece, balanced)
    return dict(m=m, small_piece_bound=small_piece, balanced_bound=balanced,
                total_marks_upper_bound=upper, deficit_against_two_m=2 * m - upper)


if __name__ == "__main__":
    print(json.dumps(dict(small_exhaustive=small_exhaustive(),
                          finite_bounds=[one_scale_bound(m, q) for m in [1024, 65536, 1048576]
                                         for q in [1, 3, 144]],
                          unrestricted_affine_bounds=[all_slopes_bound(m)
                                                      for m in [65536, 1048576]]), indent=2))
