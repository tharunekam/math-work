"""Seeded experiment on the closure of the linear antecedents of Vega16 H2.

LPs only generate candidate rational points. Every retained sample, inequality
and candidate mask is checked over integers before it is included in results.
The experiment does not certify coverage of untested weights.
"""
from fractions import Fraction
from functools import reduce
from math import lcm
import json
import numpy as np
from scipy.optimize import linprog
from model import EDGES, ORDER, vertices
from independent_pairs import maximal_sets, pair_half


def sample_weights(size=1000, seed=160):
    rng = np.random.default_rng(seed)
    masks = maximal_sets()
    A = [[int(i in vertices(m)) for i in range(ORDER)] for m in masks]
    A += [[-int(i < 8) for i in range(ORDER)],
          [int(i in (8, 10, 12, 15))-int(i in (9, 11, 13, 14)) for i in range(ORDER)]]
    bounds = [0.4] * len(masks) + [-0.5, 0]
    eq = [np.ones(ORDER)]
    points = set()
    for _ in range(size):
        lp = linprog(rng.normal(size=ORDER), A_ub=A, b_ub=bounds, A_eq=eq, b_eq=[1], bounds=(0,None))
        if lp.success:
            w = tuple(Fraction(float(v)).limit_denominator(1_000_000) for v in lp.x)
            assert sum(w) == 1
            if all(sum(c*v for c,v in zip(row,w)) <= Fraction(str(b)) for row,b in zip(A,bounds)):
                points.add(w)
    points = sorted(points)
    unique_vertices = len(points)
    for _ in range(size):
        indices = rng.integers(0, unique_vertices, size=4)
        points.append(tuple(sum(points[i][k] for i in indices)/4 for k in range(ORDER)))
    return unique_vertices, points


def sample(size=1000, seed=160):
    unique_vertices, points = sample_weights(size, seed)
    samples = []
    for w in points:
        scale = reduce(lcm,(v.denominator for v in w),2)
        iw = [int(v*scale) for v in w]
        sol = pair_half(iw)
        if sol is None:
            samples.append((None,w))
            continue
        score,mask,j,rest = sol
        s = [v if mask >> i & 1 else rest if i == j else 0 for i,v in enumerate(iw)]
        assert sum(s)*2 == scale and all(0 <= v <= t for v,t in zip(s,iw))
        assert score == 2*sum(s[i]*s[j] for i,j in EDGES)
        samples.append((Fraction(score,scale**2),w))
    bad = sorted(((q,w) for q,w in samples if q is not None and q>Fraction(1,25)),reverse=True)
    missing = sum(q is None for q,w in samples)
    return {'seed':seed,'lp_vertex_count_sampled':unique_vertices,'total':len(points),
            'certified_sample_count':len(samples)-len(bad)-missing,'infeasible_template_count':missing,
            'above_bound_count':len(bad),'largest_costs':[{'energy':str(q),'weights':[str(v) for v in w]} for q,w in bad[:5]]}


if __name__ == '__main__':
    print(json.dumps(sample(),indent=2))
