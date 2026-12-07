"""Recompute the finite seven-prime obstruction and the universal upper bounds."""
from itertools import combinations
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from independent_check import decode, primes_through, upper_verified


def first_residues(edges, first):
    return [{"p": right-left, "r": (left-first) % (right-left)}
            for left, right in edges]


def three_disjoint_pairs(primes):
    by_gap = {}
    for a, b in combinations(primes, 2):
        by_gap.setdefault(b-a, []).append((a, b))
    return [(gap, group) for gap, pairs in by_gap.items()
            for group in combinations(pairs, 3)
            if len({p for pair in group for p in pair}) == 6]


def main():
    edges = [(0,79), (0,97), (8,79), (8,81), (8,97), (14,81), (14,97)]
    first = 1 + max(2*left-right for left, right in edges)
    last = min(2*right-left for left, right in edges) - 1
    assert (first, last) == (-52, 147)
    rows = first_residues(edges, first)
    primes = primes_through(97)
    assert all(row["p"] in primes for row in rows)
    assert len({row["p"] for row in rows}) == 7
    z, period, neighbors = decode(rows, last-first+1)
    assert (z, period) == (17_273_669_444_822, 19_657_257_924_641)
    assert neighbors == [52,60,66,131,133,149]
    large = [p for p in primes if 3*p > 200]
    assert large == [67,71,73,79,83,89,97] and not three_disjoint_pairs(large)

    # At 83 and 89 the same six rows realize a 182-slot obstruction.
    lower83 = [61,67,71]
    assert len({p for a in lower83 for p in (a,a+12) if p in primes_through(83)}) == 6
    assert 3*min(lower83) == 183

    upper = []
    for n, width in [(89,183), (97,201)]:
        ok, states, peak = upper_verified(primes_through(n), width)
        assert ok
        upper.append({"n":n, "width":width, "expanded_states":states, "peak_masks":peak})
    report = {"slot_widths":{"83":183, "89":183, "97":201}, "upper":upper,
              "lower97":{"start":z, "width":200, "period":period,
                         "rows":rows, "neighbors":neighbors},
              "large_primes_for_six_at_97":large,
              "three_disjoint_equal_gap_pairs_at_97":three_disjoint_pairs(large)}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
