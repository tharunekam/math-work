"""Exact projective constructions and Jacobian for the eleven cubic labels."""

from collections import Counter
from functools import reduce
from itertools import combinations
import json

import sympy as sp
from sympy.polys.rings import ring


vertices = tuple(range(-5, 6))
edges = tuple(e for e in combinations(vertices, 3) if sum(e) == 0)
R, X, Y = ring('X,Y', sp.QQ)


def construct(seed, allowed=edges):
    known = set(seed)
    steps = []
    while True:
        for t in vertices:
            if t in known:
                continue
            usable = [e for e in allowed if t in e and all(i == t or i in known for i in e)]
            if len(usable) >= 2:
                steps.append((t, usable[0], usable[1]))
                known.add(t)
                break
        else:
            return known, steps


def cross(p, q):
    return tuple(p[(i + 1) % 3] * q[(i + 2) % 3]
                 - p[(i + 2) % 3] * q[(i + 1) % 3] for i in range(3))


def primitive(p):
    assert any(p), 'identically undefined projective join or meet'
    common = reduce(lambda a, b: a.gcd(b), p)
    return tuple(a.exquo(common) for a in p)


def symbolic_check(seed, steps, return_points=False):
    assert not any(set(e) <= set(seed) for e in edges)
    zero, one = R.zero, R.one
    points = dict(zip(seed, [(one, zero, zero), (zero, one, zero), (zero, zero, one),
                             (one, one, one), (X, Y, one)]))
    used = set()
    for t, first, second in steps:
        joins = []
        for e in (first, second):
            i, j = [s for s in e if s != t]
            joins.append(primitive(cross(points[i], points[j])))
            used.add(e)
        points[t] = primitive(cross(*joins))
    omitted, = set(edges) - used
    i, j, k = omitted
    determinant = sum(a * b for a, b in zip(points[i], cross(points[j], points[k])))
    assert determinant == zero, (seed, omitted, determinant)
    if return_points:
        return omitted, points
    return omitted


closure_sizes = Counter()
successes = []
for seed in combinations(vertices, 5):
    reached, steps = construct(seed)
    closure_sizes[len(reached)] += 1
    if len(reached) == len(vertices):
        successes.append((seed, symbolic_check(seed, steps)))

example_seed = (-5, -4, -3, -1, 0)
example_steps = [
    (4, (-4, 0, 4), (-3, -1, 4)),
    (1, (-5, 1, 4), (-1, 0, 1)),
    (3, (-4, 1, 3), (-3, 0, 3)),
    (2, (-5, 2, 3), (-3, 1, 2)),
    (-2, (-2, -1, 3), (-2, 0, 2)),
    (5, (-5, 0, 5), (-4, -1, 5)),
]
omitted, example = symbolic_check(example_seed, example_steps, return_points=True)
assert omitted == (-3, -2, 5)
assert example[-2][1] == Y * example[-2][0]
assert example[5][1] == Y * example[5][0]
assert example[5][2] == example[5][0]
base = sp.Matrix([[sp.Rational(37, 48), sp.Rational(-1, 48), sp.Rational(7, 4)],
                  [sp.Rational(49, 72), sp.Rational(-1, 72), sp.Rational(5, 3)],
                  [sp.Rational(61, 120), sp.Rational(-1, 120), sp.Rational(3, 2)]])
def at_label(j):
    return base * sp.Matrix([j, j**3, 1])

assert base.det() != 0
U0, V0 = sp.Rational(7, 6), sp.Rational(10, 9)
for j in vertices:
    q = sp.Matrix([c.as_expr().subs(dict(zip(map(lambda g: g.as_expr(), (X, Y)), (U0, V0))))
                   for c in example[j]])
    assert q != sp.zeros(3, 1) and q.cross(at_label(j)) == sp.zeros(3, 1)

rows = []
for x, y, z in edges:
    weights = {x: y - z, y: z - x, z: x - y}
    slope = x*x + x*y + y*y
    rows.append([component for t in vertices for component in
                 (-slope * weights.get(t, 0), weights.get(t, 0))])
jacobian = sp.Matrix(rows)
stress = [1, -5, 10, -5, 20, -25, 10, -25, -15, 100, 100, -160, 280]
assert jacobian.T * sp.Matrix(stress) == sp.zeros(22, 1)
assert jacobian.rank() == 12
assert all(jacobian[:j, :].col_join(jacobian[j+1:, :]).rank() == 12 for j in range(13))

print(json.dumps({
    'seed_sets': 462,
    'closure_size_counts': dict(sorted(closure_sizes.items())),
    'exact_zero_determinants_for_all_successful_greedy_charts': len(successes),
    'charts': [{'seed': seed, 'omitted': omitted} for seed, omitted in successes],
    'example_seed': example_seed,
    'example_steps': example_steps,
    'example_final_primitive_points': {j: list(map(str, example[j])) for j in (-3,-2,5)},
    'lexicographic_edges': edges,
    'jacobian_rank_at_integer_cubic': 12,
    'all_single_deletion_ranks': 12,
    'left_stress': stress,
}, indent=2))
