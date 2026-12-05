"""Screen every multiple whose index has a specified prime divisor, on each of the six marked rays."""
import json
import sys
from math import isqrt

from check_conic import hom
from pell_group_sections import A, B, add, equal, integral_tail, marks_x, marks_y, params
from verify_group_sections import bounds, monic_sum, points


def finite_parameters(coord, cutoff, generate):
    degree = max(coord.n.degree(), coord.d.degree())
    count = 0
    matches = []
    for u, v, _, t, s in generate(cutoff.bit_length()):
        if v > cutoff:
            continue
        count += 1
        numerator = hom(coord.n, u, v, degree)
        denominator = hom(coord.d, u, v, degree)
        if denominator and numerator % denominator == 0:
            matches.append(t)
    return count, matches


def binary_multiple(point, n):
    out = None
    while n:
        if n % 2:
            out = monic_sum(out, point)
        n //= 2
        if n:
            point = monic_sum(point, point)
    return out


def run(prime, mark):
    assert prime >= 3 and all(prime % q for q in range(2, isqrt(prime)+1))
    base = (marks_x[mark], marks_y[mark])
    point = base
    for _ in range(1, prime):
        point = add(point, base)
    assert point is not None
    coordinate = 9*A*point[0]
    other = binary_multiple((A*base[0], A*base[1]), prime)
    assert other is not None and equal(9*other[0],coordinate)
    full = 9*other[0]+3*B
    order, _, first = integral_tail(coordinate)
    second, separate_order = bounds(full)
    primary, hits = finite_parameters(coordinate, first, params)
    independent, other_hits = finite_parameters(full, second, points)
    assert hits == other_hits
    row = dict(prime=prime, mark=mark, degree=max(full.n.degree(),full.d.degree()),
               primary_pole_order=order, secondary_pole_order=separate_order,
               primary_cutoff=first, secondary_cutoff=second, primary_finite=primary,
               secondary_finite=independent, integral_short_parameters=hits)
    print(json.dumps(row,separators=(',',':')),flush=True)


if __name__ == '__main__':
    for prime in map(int,sys.argv[1:]):
        for mark in range(6):
            run(prime,mark)
