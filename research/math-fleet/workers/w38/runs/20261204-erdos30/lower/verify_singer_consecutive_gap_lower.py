#!/usr/bin/env python3
"""Check the consecutive-spacing bounds exactly on five cyclic difference sets."""
from itertools import combinations
import json
from math import comb, gcd, isqrt

from verify_singer_polarity_exact import singer_binary


def ceil_div(a, b):
    return -((-a) // b)


def run_count(good):
    """Nonempty cyclic segments inside a proper subset, split at an excluded site."""
    n = len(good)
    excluded = good.index(False)
    count = length = 0
    for t in range(1, n + 1):
        if good[(excluded + t) % n]:
            length += 1
            count += length
        else:
            length = 0
    return count


def verify(q, base):
    n, v = q + 1, q*q + q + 1
    minimum_max = [v] * n
    copies = rows = comparisons = thresholds = crops = 0
    for a in range(1, v):
        if gcd(a, v) != 1:
            continue
        copies += 1
        d = sorted((a * x) % v for x in base)
        assert len(d) == n and len(set(d)) == n
        lifted = d + [x + v for x in d]
        spacing = [[lifted[i+k] - d[i] for i in range(n)] for k in range(n)]
        assert sorted(x for row in spacing[1:] for x in row) == list(range(1, v))
        # Each nonzero residue has a unique rank. The suffix count in distance
        # order counts exactly the short arcs of rank at least k.
        ranks = [0] * v
        for k in range(1, n):
            for value in spacing[k]:
                ranks[value] = k
        for k in range(1, n):
            rows += 1
            gaps = spacing[k]
            ordered = sorted(gaps)
            maximum = ordered[-1]
            minimum_max[k] = min(minimum_max[k], maximum)
            assert sum(gaps) == k*v
            assert len(set(gaps)) == n
            basic = ceil_div(k*v + comb(n, 2), n)
            b = basic - n*k
            if 2*k <= n:
                assert b == ceil_div(n, 2) - k
            for j, gap in enumerate(ordered, 1):
                assert gap <= n*(k-1) + comb(j, 2) + 1
                comparisons += 1
            for s in range(n + 1):
                bound = ceil_div(k*v + comb(n, 2) + s*b - comb(s, 3), n)
                assert maximum >= bound
                comparisons += 1
                if s < n:
                    sharper = ceil_div(k*v + comb(n, 2) - s*n*k - comb(s, 3), n-s)
                    assert maximum >= sharper
                    comparisons += 1
            rank_count = 0
            for cutoff in range(maximum):
                rank_count += ranks[cutoff] >= k
                good = [g <= cutoff for g in gaps]
                assert not all(good)
                segments = run_count(good)
                assert rank_count <= segments <= comb(sum(good) + 1, 2)
                assert cutoff <= n*(k-1) + segments
                thresholds += 1
            start = gaps.index(maximum)
            end = (start + k) % n
            kept = sorted((x - d[end]) % v + 1 for x in d
                          if (x - d[end]) % v <= v - maximum)
            assert len(kept) == n - k + 1
            assert kept[0] == 1 and kept[-1] == v - maximum + 1
            differences = [y - x for x, y in combinations(kept, 2)]
            assert len(set(differences)) == len(differences)
            crops += 1
    baseline = q + 1 + q//2
    b1 = baseline - n
    best = max(ceil_div(v + comb(n, 2) - s*n - comb(s, 3), n-s)
               for s in range(n))
    s = isqrt(q)
    # Exact rational precursor to the square-root estimate in the note.
    assert 6*(s*b1 - comb(s, 3)) >= s*(2*q - 3)
    assert baseline == ceil_div(v + comb(n, 2), n)
    return dict(q=q, affine_unit_multipliers=copies, ranks=rows,
                order_and_aggregate_comparisons=comparisons,
                proper_mask_thresholds=thresholds, verified_integer_crops=crops,
                simple_max_gap_bound=baseline, improved_max_gap_bound=best,
                minimum_observed_max_gap=minimum_max[1],
                proved_interval_for_all_marks=v - best + 1)


def main():
    sets = {2: (0, 1, 3), 3: (0, 1, 3, 9), 5: (0, 1, 3, 8, 12, 18),
            8: singer_binary(8, 529), 16: singer_binary(16, 4179)}
    reports = [verify(q, d) for q, d in sets.items()]
    print(json.dumps(dict(status="PASS", arithmetic="exact integers",
                          scope="All unit multipliers of the five listed base sets. "
                                "Translations preserve the cyclic spacing rows up to rotation.",
                          reports=reports), indent=2))


if __name__ == "__main__":
    main()
