"""Exact arithmetic in rational turns for the two extremal phase examples."""

from fractions import Fraction as F
from math import comb
from collections import Counter
import json


def unit_orbit(degree, turn):
    return {((k+turn) / degree) % 1 for k in range(degree)}


def case(m, n, predict):
    alpha = F(1,10)
    a, b = unit_orbit(m, alpha), unit_orbit(n, -alpha)
    union = a | b
    assert len(union) == m+n and sum(union) % 1 == 0
    assert not union & {0, F(1,2)}
    assert not union & {(-q) % 1 for q in union}
    if predict:
        Q = union | {F(1,2)}
    else:
        Q = union - {min(a)}
    zeta = sum(Q) % 1
    assert len(Q) == 35 and (zeta in Q) == predict
    assert not any(((-q)%1 in Q and (-q)%1 != q) for q in Q)
    for j in range(1,m+1):
        # The j-th powers of a complete orbit are a union of identical regular
        # polygons. A polygon with more than one vertex sums to zero exactly.
        survivors = Counter()
        for orbit in (a,b):
            powered = Counter((j*q)%1 for q in orbit)
            assert len(set(powered.values())) == 1
            translate = min(powered)
            assert {(q-translate)%1 for q in powered} == {F(i,len(powered)) for i in range(len(powered))}
            if len(powered) == 1:
                survivors.update(powered)
        assert survivors == (Counter({alpha:m}) if j==m else {})
    return dict(degrees=[m,n], points=2+len(Q), predicted=predict,
                distinct_radii_at_marked_chord=35, first_failing_test=m,
                residual_power_sum_at_failure=f"{m} times exp(2*pi*i/10)")


if __name__ == "__main__":
    # Model-independent improvement to the four-set union bound at 23 bad chords.
    pairs_of_bad_edges = comb(23,2)
    adjacent_pairs_min = 2*23-37
    overlap_witnesses = pairs_of_bad_edges + 33*adjacent_pairs_min
    common_quartets = comb(37,4) - 23*comb(35,2) + (overlap_witnesses + 2)//3
    assert common_quartets == 52544
    print(json.dumps(dict(unconditional=case(17,19,False), predicted=case(16,18,True),
                          elementary_quartet_lower_bound=common_quartets),indent=2))
