"""Exact four-parameter verification for the 5-by-5 tripartite collinearity circuit."""

import json

import sympy as sp
from sympy.polys.rings import ring


def cross(p, q):
    """Homogeneous join or meet."""
    return tuple(
        p[(i + 1) % 3] * q[(i + 2) % 3] - p[(i + 2) % 3] * q[(i + 1) % 3]
        for i in range(3)
    )


def primitive(p):
    """Drop a common polynomial factor without changing a generic projective point."""
    assert any(p)
    common = p[0].gcd(p[1]).gcd(p[2])
    return tuple(a.exquo(common) for a in p)


def labels(i, j):
    return (f"V{i}", f"H{j}", f"D{i+j}")


def determinant(points, cell):
    first, second, third = (points[u] for u in labels(*cell))
    return sum(a * b for a, b in zip(first, cross(second, third)))


def max_coordinate_degree(p):
    return max((sum(monomial) for coordinate in p for monomial in coordinate), default=0)


x, y = sp.symbols("x y")
polynomial = sp.Poly((x - 1)**2 * (y - 1)**2 * (x - y)**2, x, y)
support = set(polynomial.monoms())
assert support == {(i, j) for i in range(5) for j in range(5) if 2 <= i+j <= 6}
coefficients = [[int(polynomial.coeff_monomial((i, j))) for j in range(5)]
                for i in range(5)]

R, A, B, C, D = ring("A,B,C,D", sp.QQ)
one = R.one
zero = R.zero
points = {
    "V0": (one, zero, zero),
    "V1": (zero, one, zero),
    "H0": (zero, zero, one),
    "H1": (one, one, one),
    "V2": (one, A, B),
    "V3": (one, C, D),
}

# Each pair of cells gives two lines spanned by already known vertices.
# Their meet constructs the previously unknown label named first.
steps = [
    ("D2", (1, 1), (2, 0)),
    ("D3", (2, 1), (3, 0)),
    ("H2", (0, 2), (1, 2)),
    ("D4", (2, 2), (3, 1)),
    ("H3", (0, 3), (1, 3)),
    ("D5", (2, 3), (3, 2)),
    ("V4", (4, 0), (4, 1)),
    ("H4", (0, 4), (1, 4)),
    ("D6", (2, 4), (3, 3)),
]
used = set()
for v, first, second in steps:
    assert v not in points
    lines = []
    for cell in (first, second):
        assert cell not in used and v in labels(*cell)
        used.add(cell)
        pair = [u for u in labels(*cell) if u != v]
        lines.append(primitive(cross(*(points[u] for u in pair))))
    points[v] = primitive(cross(*lines))

omitted, = support - used
assert omitted == (4, 2)
for cell in used:
    assert determinant(points, cell) == zero

left, middle, right = (points[u] for u in labels(*omitted))
summands = [a * b for a, b in zip(left, cross(middle, right))]
assert sum(summands) == zero

# Specialize the four free parameters to this projective frame at the grid.
base = {(A.as_expr()): 2, (B.as_expr()): 0,
        (C.as_expr()): sp.Rational(3, 2), (D.as_expr()): 0}
for v, p in points.items():
    k = int(v[1:])
    expected = {"V": (k-1, k, 0), "H": (k, k, 1), "D": (k-1, k, 1)}[v[0]]
    q = tuple(c.as_expr().subs(base) for c in p)
    assert any(q) and not any(cross(q, expected)), (v, q, expected)

print(json.dumps({
    "sympy": sp.__version__,
    "stress_coefficients": coefficients,
    "support_labels": sorted(points),
    "number_of_labels": len(points),
    "number_of_cells": len(support),
    "construction": steps,
    "omitted_cell": omitted,
    "expanded_terms_in_omitted_determinant_summands": list(map(len, summands)),
    "omitted_determinant_polynomial": str(sum(summands)),
    "base": {"A": "2", "B": "0", "C": "3/2", "D": "0"},
    "base_specialization_verified_for_every_label": True,
    "max_total_degree_by_constructed_point": {v: max_coordinate_degree(points[v]) for v, _, _ in steps}
}, indent=2))
