"""Classify primitive two-coordinate signed quotient supports in the trivalent case."""
from functools import reduce
from itertools import combinations
from math import gcd

# Row signs do not affect the absolute determinant of a selected pair.
ROWS = ((0, 1), (1, 0), (0, 2), (2, 0), (0, 3), (3, 0),
        (1, 2), (1, -2), (2, 1), (2, -1))


def determinant(x, y):
    return x[0] * y[1] - x[1] * y[0]


def members(mask):
    return [row for index, row in enumerate(ROWS) if mask & (1 << index)]


def signed_orbit(mask):
    orbit = set()
    for interchange in (False, True):
        for sign in (-1, 1):
            transformed = []
            for x, y in members(mask):
                y *= sign
                if interchange:
                    x, y = y, x
                if x < 0 or (x == 0 and y < 0):
                    x, y = -x, -y
                transformed.append((x, y))
            orbit.add(sum(1 << ROWS.index(row) for row in transformed))
    return orbit


def classify():
    primitive_without_unit = []
    for mask in range(1 << len(ROWS)):
        minors = [abs(determinant(x, y)) for x, y in combinations(members(mask), 2)]
        if 1 not in minors and reduce(gcd, minors, 0) == 1:
            primitive_without_unit.append(mask)
    minimal = [m for m in primitive_without_unit
               if not any(q != m and q & m == q for q in primitive_without_unit)]
    maximal = [m for m in primitive_without_unit
               if not any(q != m and q & m == m for q in primitive_without_unit)]
    return primitive_without_unit, minimal, maximal


if __name__ == "__main__":
    families, minimal, maximal = classify()
    assert (len(families), len(minimal), len(maximal)) == (231, 33, 3)
    assert {min(signed_orbit(m)) for m in maximal} == {254, 1020}
    print("Primitive supports with no unit pair:", len(families))
    for label, collection in (("minimal", minimal), ("maximal", maximal)):
        reps = sorted({min(signed_orbit(m)) for m in collection})
        print(label, "supports:", len(collection), "orbits:", len(reps))
        for m in reps:
            print(m, len(signed_orbit(m)), members(m))
