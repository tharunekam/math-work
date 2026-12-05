"""Replay the sharp rank loss in full simplex cone coordinates over F2."""
from itertools import combinations
from math import comb
import json


def rank(columns):
    pivots = {}
    for value in columns:
        while value:
            lead = value.bit_length() - 1
            if lead not in pivots:
                pivots[lead] = value
                break
            value ^= pivots[lead]
    return len(pivots)


def verify(m, n, d, q):
    k = m - n
    s = n - d
    apex = m - 1
    core = set(range(s - 1))
    outside = sorted(set(range(apex)) - core)
    missing = [core | {v} for v in outside[:q]]
    chart = [set(r) for r in combinations(range(apex), n)]
    indexes = {tuple(sorted(r)): i for i, r in enumerate(chart)}
    cone_slots = [r for r in chart if not any(e <= r for e in missing)]
    all_ridges = [set(r) for r in combinations(range(m), n) if any(e <= set(r) for e in missing)]
    # Full cycle basis b_u = boundary of {apex} union u. Each physical
    # ridge coordinate below is read literally on all those columns.
    rows = []
    for ridge in all_ridges:
        if apex not in ridge:
            rows.append(1 << indexes[tuple(sorted(ridge))])
        else:
            face = ridge - {apex}
            rows.append(sum(1 << j for j, r in enumerate(chart) if face <= r))
    lower = sum(comb(k + d - 1 - i, d) for i in range(q))
    assert lower == len(chart) - len(cone_slots) == rank(rows)
    assert cone_slots  # The cone has the specified positive dimension.
    return dict(m=m,n=n,d=d,q=q,deficit=lower,occupied_top=len(cone_slots),annihilator_rank=rank(rows))


if __name__ == '__main__':
    results = [verify(m, n, d, q) for m, n in ((8, 3), (9, 4), (10, 5), (11, 6))
               for d in range(n - 1) for q in range(1, m - n + 1)]
    print(json.dumps(dict(cases=len(results),values=results), indent=2))
