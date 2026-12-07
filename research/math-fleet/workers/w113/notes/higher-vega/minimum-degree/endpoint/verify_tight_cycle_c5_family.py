"""Exact sparse halves on a C5-mappable graph with six tight landmarks.

Only the integer k>=1 ray is needed. No graph solver or numerical approximation
is used. Each endpoint policy contributes an integer quadratic on an interval.
"""
from functools import lru_cache
from itertools import combinations
import json


def bits(vertices):
    return sum(1 << i for i in vertices)


def adjacent_colour(i, j):
    return (i - j) % 5 in (1, 4)


def construction():
    colours = [0, 1, 2, 3, 2, 1]
    labels = [bits(((i-1) % 6, (i+1) % 6)) for i in range(6)]
    capacities = [(1, 0)] * 6  # a + b*k
    for c in range(5):
        compatible = [i for i in range(6) if adjacent_colour(c, colours[i])]
        for pair in combinations(compatible, 2):
            t = bits(pair)
            assigned = sum(colours[i] == c and labels[i] == t for i in range(6))
            colours.append(c)
            labels.append(t)
            capacities.append((-assigned, 6 if len(compatible) == 2 else 2))
    def joins(i, j):
        return (bool(labels[j] >> i & 1) if i < 6 else
                bool(labels[i] >> j & 1) if j < 6 else adjacent_colour(colours[i], colours[j]))
    rows = [bits(j for j in range(15) if joins(i, j)) for i in range(15)]
    assert all((rows[i] >> j & 1) == (rows[j] >> i & 1) for i in range(15) for j in range(15))
    assert all(not joins(i,j) or adjacent_colour(colours[i], colours[j])
               for i in range(15) for j in range(15))
    # Every pair outside the target balanced C5 already has an occupied
    # common-neighbor cell. Every maximal triangle-free completion stays in C5.
    assert all(rows[i] & rows[j] for i in range(15) for j in range(15)
               if not adjacent_colour(colours[i], colours[j]))
    assert all((r & 63).bit_count() == 2 for r in rows)
    assert [r & 63 for r in rows[:6]] == labels[:6]
    assert all(a+b > 0 and b >= 0 for a, b in capacities)
    for c in range(5):
        assert tuple(sum(capacities[i][j] for i in range(15) if colours[i] == c)
                     for j in (0, 1)) == (0, 6)
    degrees = [tuple(sum(capacities[i][j] for i in range(15) if r >> i & 1)
                     for j in (0, 1)) for r in rows]
    assert degrees[:6] == [(0, 10)] * 6
    assert set(degrees[6:]) == {(-1, 12), (0, 12)}
    return colours, labels, capacities, rows, degrees


@lru_cache(None)
def integer_domain(r0, r1, capacity0, capacity1):
    lo, hi = 1, None
    for a,b in [(r0,r1), (capacity0-r0,capacity1-r1)]:
        if b > 0:
            lo = max(lo, -(a // b))
        elif b < 0:
            upper = a // (-b)
            hi = upper if hi is None else min(hi, upper)
        elif a < 0:
            return None
    return None if hi is not None and lo > hi else (lo,hi)


def minimum_on_integers(c, b, a, lo, hi):
    pts = {lo}
    if hi is not None:
        pts.add(hi)
    elif a < 0 or (a == 0 and b < 0):
        raise ValueError('unbounded negative difference')
    if a > 0:
        m = -b // (2*a)
        pts.update(k for k in [m,m+1] if k >= lo and (hi is None or k <= hi))
    return min(c+b*k+a*k*k for k in pts)


def main():
    colours, labels, capacity, rows, degrees = construction()
    n = len(rows)
    w0, w1, e0, e1, e2 = ([0] * (1 << n) for _ in range(5))
    pieces = set()
    policies = 0
    realizing = None
    for full in range(1 << n):
        if full:
            f = full & -full
            i = f.bit_length()-1
            prev = full ^ f
            a,b = capacity[i]
            nb = prev & rows[i]
            w0[full], w1[full] = w0[prev]+a, w1[prev]+b
            e0[full] = e0[prev]+a*w0[nb]
            e1[full] = e1[prev]+a*w1[nb]+b*w0[nb]
            e2[full] = e2[prev]+b*w1[nb]
        r0, r1 = -w0[full], 15-w1[full]
        rest = ((1 << n)-1) ^ full
        while rest:
            f = rest & -rest
            rest ^= f
            i = f.bit_length()-1
            dom = integer_domain(r0, r1, *capacity[i])
            if dom is None:
                continue
            nb = full & rows[i]
            costs = (e0[full]+r0*w0[nb], e1[full]+r0*w1[nb]+r1*w0[nb], e2[full]+r1*w1[nb])
            pieces.add((*costs,*dom))
            policies += 1
            if (full, i) == (18358, 12):
                assert dom == (1,None) and costs == (2,-7,18)
                realizing = dict(full=full, pivot=i, pivot_mass=[r0,r1])
    assert realizing is not None
    for c,b,a,lo,hi in pieces:
        assert minimum_on_integers(c-2,b+7,a-18,lo,hi) >= 0
    total = (1 << n)-1
    assert (e0[total],e1[total],e2[total]) == (2,-12,180)
    print(json.dumps(dict(order='30k', parameter='positive integer k', colours=colours,
             neighborhood_of_six=labels, capacities=capacity, adjacency=rows, degrees=degrees,
             unique_maximal_completion='balanced complete C5',
             complete_C5_edges='180k^2', missing_edges='12k-2', graph_edges='180k^2-12k+2',
             endpoint_policies_considered=n*(1 << (n-1)), feasible_policies=policies,
             distinct_quadratics_with_integer_domain=len(pieces), half_size='15k',
             minimum_half_edges='18k^2-7k+2', optimizer=realizing), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
