"""Verify a projective 5 by 5 grid closure identity in an integer polynomial ring."""

from functools import reduce

from sympy.polys.domains import ZZ
from sympy.polys.rings import ring


R, x, y, u, v = ring("x,y,u,v", ZZ)
one, zero = R.one, R.zero


def cross(left, right):
    return [
        left[1] * right[2] - left[2] * right[1],
        left[2] * right[0] - left[0] * right[2],
        left[0] * right[1] - left[1] * right[0],
    ]


def primitive(coords):
    common = reduce(lambda a, b: a.gcd(b), coords, zero)
    assert common != zero, "identically undefined projective point or line"
    return [coord.exquo(common) for coord in coords]


points = {
    "A0": [one, zero, zero], "A1": [zero, one, zero],
    "B0": [zero, zero, one], "B1": [one, one, one],
    "A2": [one, x, y], "A3": [one, u, v],
}
construction = [
    ("C2", "A1", "B1", "A2", "B0"),
    ("C3", "A2", "B1", "A3", "B0"),
    ("B2", "A0", "C2", "A1", "C3"),
    ("C4", "A2", "B2", "A3", "B1"),
    ("B3", "A0", "C3", "A1", "C4"),
    ("C5", "A2", "B3", "A3", "B2"),
    ("A4", "B0", "C4", "B1", "C5"),
    ("B4", "A0", "C4", "A1", "C5"),
    ("C6", "A2", "B4", "A3", "B3"),
]
imposed = set()
for label, a, b, c, d in construction:
    first_line = primitive(cross(points[a], points[b]))
    second_line = primitive(cross(points[c], points[d]))
    points[label] = primitive(cross(first_line, second_line))
    imposed.update((frozenset((label, a, b)), frozenset((label, c, d))))

core = {frozenset((f"A{i}", f"B{j}", f"C{i+j}"))
        for i in range(5) for j in range(5) if 2 <= i + j <= 6}
last = frozenset(("A4", "B2", "C6"))
assert len(imposed) == 18 and imposed | {last} == core
line = cross(points["A4"], points["B2"])
determinant = sum((a * b for a, b in zip(line, points["C6"])), zero)
assert determinant == zero, "remaining determinant is a nonzero polynomial"
print("19 core triples, 18 imposed; det(A4,B2,C6) = 0 in Z[x,y,u,v].")
