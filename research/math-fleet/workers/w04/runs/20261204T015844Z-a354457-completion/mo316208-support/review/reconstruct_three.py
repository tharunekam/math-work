"""Recover every acyclic radius triple from six moments of the exact cap cost."""

import json
from fractions import Fraction as Q
from math import isqrt

from reciprocal_obstruction import is_zero_function


def coefficient(edges, order):
    """Coefficient of n^(-order) in the rational sum at infinity."""
    total = Q(0)
    for a, b in edges:
        if min(a, b) >= 0:
            total += Q(a+b, 2)**(order-1) / (2*(b-a))
        else:
            u, radius, sign = (a, -b, 1) if b < 0 else (b, -a, -1)
            assert u >= 0 and radius > 0
            s = order-1
            total += Q(sign*((u+radius)**s - (u-radius)**s), 2*radius)
    return total


def rational_sqrt(q):
    if q < 0:
        return None
    a, b = isqrt(q.numerator), isqrt(q.denominator)
    return Q(a,b) if a*a == q.numerator and b*b == q.denominator else None


def reconstruct(known, forward, reverse):
    """Return every positive integral triple giving zero cost and no new digon.

    `known` contains all surviving cap edges and the proposed new high arcs.
    Degree or other cycle restrictions belonging to the enclosing graph still apply.
    """
    u, w = forward
    v = reverse
    assert u != w and min(u,w,v) >= 0
    if coefficient(known, 1) or coefficient(known, 2) + 1 or \
            coefficient(known, 3) + 2*(u+w-v):
        return []
    A = -coefficient(known, 4) - 3*(u*u + w*w - v*v)
    B = (-coefficient(known, 5) - 4*(u**3 + w**3 - v**3))/4
    C = -coefficient(known, 6) - 5*(u**4 + w**4 - v**4)

    def squares(t):
        x = (B - w*A + (v-w)*t)/(u-w)
        return x, A+t-x, t

    def quadratic(t):
        x,y,z = squares(t)
        return x*x+y*y-z*z + 10*(u*u*x + w*w*y - v*v*z) - C

    constant = quadratic(0)
    linear = (quadratic(1) - quadratic(-1))/2
    quad = (quadratic(1) + quadratic(-1))/2 - constant
    if quad:
        disc = rational_sqrt(linear*linear - 4*quad*constant)
        if disc is None:
            return []
        roots = {(-linear-disc)/(2*quad), (-linear+disc)/(2*quad)}
    elif linear:
        roots = {-constant/linear}
    else:
        if not constant:
            # In this case one forward center equals the reverse center, and
            # their radii coincide identically on the line of squared radii.
            same = (v == u and squares(0)[0] == 0) or (v == w and squares(0)[1] == 0)
            assert same
        return []
    result = []
    for t in roots:
        sq = squares(t)
        if not all(q > 0 and q.denominator == 1 for q in sq):
            continue
        radii = tuple(isqrt(q.numerator) for q in sq)
        if any(r*r != q for r,q in zip(radii,sq)):
            continue
        l1,l2,l3 = radii
        if (v,l3) in {(u,l1),(w,l2)}:
            continue
        full = known + [(u,-l1),(w,-l2),(-l3,v)]
        if is_zero_function(full):
            result.append(radii)
    return sorted(result)


def self_check():
    def compensating_high_edges(center, half_radius, sign):
        k = half_radius
        h = [(center+3*k,center+k), (center-3*k,center-k)]
        return h if sign == 1 else [(b,a) for a,b in h]

    records = []
    for v, k, expected in [(44,7,[(26,10,14)]), (65,7,[(26,10,14)]), (65,13,[])]:
        known = (compensating_high_edges(65,13,1) + compensating_high_edges(51,5,1)
                 + compensating_high_edges(v,k,-1))
        result = reconstruct(known, (65,51), v)
        assert result == expected
        records.append({'forward_centers': [65,51], 'reverse_center': v,
                        'radii': result, 'fixture_reverse_radius': 2*k})
    print(json.dumps(records, indent=2))


if __name__ == '__main__':
    self_check()
