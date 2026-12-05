#!/usr/bin/env python3
"""Integer consistency checks for regular sphere counts at exponent 7/4.

These are counts for inequalities, not adjacency data or graphs.
"""

from math import comb
import json


def check(k):
    assert k >= 10 and k % 10 == 0
    a = k**4
    n = k**7 + 1
    d = 2*k**3
    h = 16*k*k  # matched edges for each pair of branches at each root
    assert 4*(d+1) > 7*k**3   # tangent upper bound for F(a)-F(a-1)
    assert n > d*d + 1 and d <= a//2
    assert 1 <= h <= d-2
    M = d*(d-1)
    P = comb(d, 2)*h
    edge_load = (d-1)*h
    E = n*d//2
    C = n*P//5
    assert 2*E == n*d
    assert 2*P == d*edge_load
    assert 5*C == E*edge_load == n*P
    assert edge_load <= (d-1)**2
    assert 2*M+2-edge_load <= n  # union of the two full second spheres
    for t in range(2, d+1):
        y = t*(d-1)
        K = min(a-d+t,a-1)
        edges = comb(t,2)*h
        assert 2*edges*K >= y*y-K*y
        if t == 2:
            assert y-edges <= K
        if t == 3:
            assert 4*y <= 9*K and edges >= 9*(y-2*K)
    assert 7*d <= 3*a + 13
    one_sided = d-1
    neither = a-1-2*one_sided
    assert neither >= d-1  # enough raw carriers for the omitted-branch count
    assert (d-1)-h >= 1   # each nonomitted branch has a nonopposite candidate
    assert n-(2+2*M-edge_load) >= neither
    return {'k': k, 'a': a, 'n': n, 'd': d, 'all_t_checked': d-1,
            'opposites_per_edge': edge_load, 'pentagons': C,
            'max_covered_incidence_fraction': f'{a-1}/{edge_load}'}


if __name__ == '__main__':
    print(json.dumps([check(k) for k in (10, 20, 30)], indent=2))
