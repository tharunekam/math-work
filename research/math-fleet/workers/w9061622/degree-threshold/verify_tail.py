"""Exact integer checks for the degree-threshold and low-leave bounds."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json


def threshold_audit(a):
    n = len(a)
    g = [x.bit_count() for x in a]
    if min(g) < 2:
        return None
    leave = [0] * n
    for u, v in combinations(range(n), 2):
        common = (a[u] & a[v]).bit_count()
        if common > 1:
            return None
        if not common:
            leave[u] += 1
            leave[v] += 1
    stats = Counter(graphs=1)
    for d in range(2, min(g) + 1):
        j = [gv - d for gv in g]
        r = n - 1 - d * (d - 1)
        K = r + d - 1
        J = r // (d - 1)
        w = [sum(j[u] for u in range(n) if a[v] >> u & 1) for v in range(n)]
        assert all(leave[v] == r - (d - 1)*j[v] - w[v] and leave[v] >= g[v] % 2 for v in range(n))
        assert max(j) <= J
        for m in range(1, J + 2):
            S = [v for v in range(n) if j[v] >= m]
            s = len(S)
            mask = sum(1 << v for v in S)
            B = (r - (d - 1)*m - (d + m) % 2) // m
            if B < 0:
                assert s == 0
            x = [(neigh & mask).bit_count() for neigh in a]
            assert all(x[v] <= B for v in S)
            energy = sum((n*x[v] - s*g[v])**2 for v in range(n))
            assert energy <= K*n*s*(n - s)
            if s:
                assert max(0, s*(d+m)-n*B)**2 <= K*n*(n-s)
                t = n - s
                volume_s = sum(g[v] for v in S)
                volume_t = sum(g) - volume_s
                Q = n*n*sum(x[v] for v in S) - s*(s+2*t)*volume_s + s*s*volume_t
                assert Q**2 <= K*(n*s*t)**2
                assert max(0, n*s*(d+m) + s*t - n*n*B)**2 <= K*(n*t)**2
                stats['nonempty_classes'] += 1
            stats['thresholds'] += 1
    return stats


def polarity_graph(q):
    # Canonical representatives of projective points over the prime field.
    pts = [(1,y,z) for y,z in product(range(q),repeat=2)] + [(0,1,z) for z in range(q)] + [(0,0,1)]
    a = [0]*len(pts)
    for u,v in combinations(range(len(pts)),2):
        if sum(x*y for x,y in zip(pts[u],pts[v])) % q == 0:
            a[u] |= 1<<v
            a[v] |= 1<<u
    return a


def main():
    totals = Counter()
    by_order = {}
    for n in range(3,7):
        pairs = list(combinations(range(n), 2))
        counts = Counter()
        for word in range(1 << len(pairs)):
            a = [0]*n
            for i,(u,v) in enumerate(pairs):
                if word >> i & 1:
                    a[u] |= 1<<v
                    a[v] |= 1<<u
            result = threshold_audit(a)
            if result is not None:
                counts.update(result)
        totals.update(counts)
        by_order[n] = dict(counts)
    polarity = {}
    for q in [2,3,5,7,11]:
        a = polarity_graph(q)
        result = threshold_audit(a)
        assert result is not None
        polarity[q] = dict(order=len(a), **result)
    # Check the displayed half-integral Ramsey-offset specialization exactly.
    for d in range(1200, 10001):
        r = 3*(d-1)
        k, m, J = 1, 2, 3
        K, b0, t = r+d-1, Fraction(5,4), (d-1)//2
        hp = (d+m)*b0 + (d-1)*m-r
        hn = r-(d-1)*k-(d+k)*b0-t
        assert hp == Fraction(d+14,4) and hn >= Fraction(d-11,4) > 0
        assert (b0-k)*hp**2 > (J-k)*K*Fraction(J**2,4)
    d, n, s, t, r, K, D, B = 7, 49, 15, 34, 6, 12, 8, 0
    assert d*n+s == 358 and n*r-2*d*s == 84
    old = (max(0, s*D-n*B)**2, K*n*t)
    signed = (max(0,n*s*D+s*t-n*n*B)**2, K*(n*t)**2)
    assert old == (14400,19992) and signed == (40832100,33306672)
    print(json.dumps(dict(all_labelled_orders=by_order,small_totals=totals,
        orthogonal_polarity_graphs=polarity,obstructed_histogram=dict(order=n,high=s,low=t,weighted_test=old,signed_test=signed),specialization_check=[1200,10000]),indent=2))

if __name__ == '__main__':
    main()
