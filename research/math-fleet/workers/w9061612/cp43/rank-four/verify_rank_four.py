"""Exclude one W05 unary rank assignment by eliminating its unknown rank-four length.

Run from the repository root. The geometric model and input intervals are
inherited from W05, with no assumption about the other two missing ranks.
"""
from collections import defaultdict
from functools import lru_cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path
import hashlib
import json

import sympy as sp

FOLDER = Path("research/math-fleet/workers/w05/runs/20261203T2355Z-jsp000899")
RANKS = (8, 1, 3, 7, 5)
QUARTETS = ((0, 3, 7, 9), (0, 3, 7, 10), (1, 2, 7, 11), (3, 6, 10, 12))
c, z, t, u = sp.symbols("c z t u")
ONE = sp.Poly(1, c, domain=sp.QQ)
ZERO = sp.Poly(0, c, domain=sp.QQ)
ENDPOINTS = sp.Poly((17*c - 15) * (c - 1), c, domain=sp.QQ)

def checked(path, blob):
    raw = path.read_bytes()
    assert hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() == blob
    return raw

def has_root(p):
    if p.is_zero:
        return True
    p = p.sqf_part()
    p = p.exquo(p.gcd(ENDPOINTS))
    return p.degree() > 0 and p.count_roots(sp.Rational(15, 17), 1) > 0

def pair(i, j):
    return (i, j-i) if j-i <= 6 else (j, 13+i-j)

@lru_cache(None)
def gram_factors(lengths):
    # Twice the Gram matrix for three vectors based at the first point.
    a, b, d, e, f, g = lengths
    v, w, h = a+b-e, a+d-f, b+d-g
    determinant = 8*a*b*d + 2*v*w*h - 2*a*h*h - 2*b*w*w - 2*d*v*v
    p = sp.Poly(determinant, c, z)
    if p.is_zero:
        return None
    return tuple(sp.Poly(q, c, z) for q, multiplicity in p.factor_list()[1])

@lru_cache(None)
def cannot_vanish(f, low, high):
    # Rank four strictly separates ranks three and five.
    # z=(low+high*u)/(1+u), c=(15+17*t)/(17*(1+t)), with u,t>0.
    dz = f.degree(z)
    first = sp.Poly(sum(a*c**i * (low+high*u)**j * (1+u)**(dz-j)
                        for (i,j),a in f.terms()), c, u)
    dc = first.degree(c)
    second = sp.Poly(sum(a * (15+17*t)**i * 17**(dc-i) * (1+t)**(dc-i) * u**j
                         for (i,j),a in first.terms()), t, u)
    coeffs = second.coeffs()
    return all(a > 0 for a in coeffs) or all(a < 0 for a in coeffs)

def projection(f, g):
    if f.degree(z) == 0 and g.degree(z) == 0:
        return sp.Poly(f.as_expr(), c, domain=sp.QQ).gcd(sp.Poly(g.as_expr(), c, domain=sp.QQ))
    return sp.Poly(sp.resultant(f.as_expr(), g.as_expr(), z), c, domain=sp.QQ)

def main():
    audit_file = FOLDER / "resume_20261205/guarded_256_33/audit_256.py"
    checked(audit_file, "c45d375119571d8437c64384377a27fd10604e4f")
    spec = spec_from_file_location("w05_audit", audit_file)
    audit = module_from_spec(spec)
    spec.loader.exec_module(audit)
    data = checked(FOLDER / "resume_20261206/w05-hosted-47666021395-1/new-word-results40.json",
                   "50fed7264de8a6dd8985d4d4b846573fe3a55b0a")
    row, = [r for r in json.loads(data) if r["J"] == [0,1,2,3,4] and
            r["mask"] == 19 and r["word"] == "0110100110110"]
    assert list(RANKS) in row["survivors"] and len(row["survivors"]) == 4
    forms = audit.coordinate_lengths(tuple(row["J"]), row["mask"], row["word"])
    groups = defaultdict(list)
    for edge, form in forms.items():
        groups[form].append(edge)
    assert len(forms) == 26 and len(groups) == len(RANKS)
    rank_length = {4: z}
    intervals = {pair(i,j): tuple(int(v) for v in row["ranks"][2*(6*a+b-1):2*(6*a+b-1)+2])
                 for i,j in combinations(range(13), 2) for a,b in [pair(i,j)]}
    for rank, (form, edges) in zip(RANKS, groups.items()):
        assert all(h[1] == 0 for h, weight in form)
        rank_length[rank] = sp.expand(sum(weight*sp.chebyshevt(abs(h[0]), c)
                                          for h, weight in form))
        for k in edges:
            a,b = intervals[k]
            assert a <= rank <= b
            intervals[k] = (rank,rank)
    # Independently anchor the consumption order and the W05 unary convention.
    assert [rank_length[k] for k in RANKS] == [1, 2-2*c, -8*c**3+8*c**2,
        4*c**2-4*c+1, 16*c**4-16*c**3-4*c**2+4*c+1]
    assert audit.H[audit.x] == sp.Rational(1, 4)
    assert (1-audit.H[audit.x]**2) / (1+audit.H[audit.x]**2) == sp.Rational(15,17)
    low, high = rank_length[3], rank_length[5]
    constraints = []
    for quartet in QUARTETS:
        options = [range(a,b+1) for i,j in combinations(quartet,2) for a,b in [intervals[pair(i,j)]]]
        assert all(k in rank_length for interval in options for k in interval)
        remaining = set()
        for ranks in product(*options):
            factors = gram_factors(tuple(rank_length[k] for k in ranks))
            assert factors is not None
            remaining.update(f for f in factors if not cannot_vanish(f, low, high))
        constraints.append(remaining)
    branches = []
    for f in sorted(constraints[0], key=str):
        possible = ZERO
        steps = []
        for quartet, factors in zip(QUARTETS[1:],constraints[1:]):
            if f in factors:
                continue
            union = ONE
            for g in factors:
                q = projection(f,g)
                assert not q.is_zero
                if not possible.is_zero:
                    q = possible.gcd(q)
                for p, _ in q.factor_list()[1]:
                    p = sp.Poly(p,c,domain=sp.QQ).monic()
                    if has_root(p):
                        union = union.lcm(p)
            possible = possible.gcd(union)
            steps.append({"quartet":quartet, "candidate_degree":int(possible.degree())})
            if not has_root(possible):
                break
        assert possible == ONE
        branches.append({"initial_factor":str(f.as_expr()),"projections":steps})
    assert len(branches) == 3
    print(json.dumps({"word":row["word"],"marked":row["J"],"mask":row["mask"],
        "excluded_rank_assignment":RANKS,"quartets":QUARTETS,
        "numbers_of_remaining_factors":[len(fs) for fs in constraints],
        "eliminated_factors":branches,"remaining_assignments_for_word":3,
        "whole_word_excluded":False,"full_original_proved":False},indent=2))

if __name__ == "__main__":
    main()
