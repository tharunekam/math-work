"""Exact row-factorized checks of the auxiliary-column construction at n = 4."""
from itertools import combinations
import json


def check_row(n, row):
    d = row
    off = set(range(n)) - {d}
    y, z, t, s = range(n, n + 4)
    red = [frozenset((d, j)) for j in sorted(off)] + [frozenset((y, t)), frozenset((z, s))]
    blue = [frozenset((d,)), frozenset((y, s)), frozenset((z, t))]
    blue += [frozenset((j, y)) for j in sorted(off)]
    for clauses in (red, blue):
        assert set.union(set(), *clauses) == set(range(n + 4))
        assert not any(a < b for a in clauses for b in clauses)
    assert all(len(r & b) <= 1 for r in red for b in blue)
    hits = []
    good = []
    for size in range(n + 5):
        for subset in combinations(range(n + 4), size):
            h = frozenset(subset)
            if all(r & h for r in red) and all(any(r & h == {v} for r in red) for v in h):
                hits.append(h)
                if not any(b <= h for b in blue):
                    good.append(h)
    assert good == [frozenset(off | {t, s})] and frozenset((d, t, s)) in hits
    assert len(hits) == 8
    return len(red), len(blue), len(hits), len(good)


if __name__ == '__main__':
    n = 4
    rows = [check_row(n, i) for i in range(n)]
    assert len(set(rows)) == 1
    r, b, all_min, good_min = rows[0]
    print(json.dumps({'n': n, 'row_assignments_checked': n * 2**(n + 4),
                      'red_rectangles': n*r, 'blue_rectangles': n*b,
                      'global_minimal_red_hitters': all_min**n,
                      'global_good_minimal_hitters': good_min**n}, indent=2))
