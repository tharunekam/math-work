"""Certify the two symbolic Netto join cases over Z[e]/(e²-e+1)."""

import json
from itertools import combinations

ZERO = (0, 0)
ONE = (1, 0)
TWO = (2, 0)
EPSILON = (0, 1)
TWICE_EPSILON = (0, 2)


def add(z, w):
    return (z[0] + w[0], z[1] + w[1])


def subtract(z, w):
    return (z[0] - w[0], z[1] - w[1])


def multiply(z, w):
    return (z[0]*w[0] - z[1]*w[1], z[0]*w[1] + z[1]*w[0] + z[1]*w[1])


def norm(z):
    a, b = z
    return a*a + a*b + b*b


def third(a, b, square):
    coefficient = EPSILON if square else subtract(ONE, EPSILON)
    return add(a, multiply(coefficient, subtract(b, a)))


def verify():
    one_plus_e = add(ONE, EPSILON)
    base = {ZERO, ONE, TWO, EPSILON, one_plus_e, TWICE_EPSILON}
    assert third(ZERO, ONE, True) == EPSILON
    assert third(ONE, TWO, True) == one_plus_e
    assert third(EPSILON, one_plus_e, True) == TWICE_EPSILON
    assert subtract(EPSILON, TWO) == multiply(multiply(EPSILON, EPSILON), one_plus_e)
    report = {}
    for square in (True, False):
        new = third(ZERO, one_plus_e, True) if square else third(TWO, EPSILON, False)
        expected = subtract(TWICE_EPSILON, ONE) if square else add(TWICE_EPSILON, ONE)
        assert new == expected
        endpoints = [ZERO, ONE, EPSILON, new if square else TWICE_EPSILON]
        plane_points = base | {new}
        assert all(z in plane_points and add(z, ONE) in plane_points for z in endpoints)
        norms = [norm(subtract(z, w)) for z, w in combinations(endpoints, 2)]
        assert set(norms) <= {1, 3, 4}
        report["square" if square else "nonsquare"] = {
            "extra_point": new,
            "lower_endpoints": endpoints,
            "norms_of_pairwise_differences": norms,
        }
    return report


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
