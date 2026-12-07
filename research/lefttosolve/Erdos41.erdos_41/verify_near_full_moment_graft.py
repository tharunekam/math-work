"""Finite audits for the prime three-moment donor graft. Python standard library."""
from fractions import Fraction
from math import sqrt
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import hashlib
import json


def curve(x, p):
    return x, x*x % p, x**3 % p


def add(x, y, p):
    return tuple((a+b) % p for a, b in zip(x, y))


def sub(x, y, p):
    return tuple((a-b) % p for a, b in zip(x, y))


def verify_holes(p):
    sites = [curve(x, p) for x in range(p)]
    omit = {p//3, 2*p//3} if p >= 19 else {p//3}
    retained = [site for i, site in enumerate(sites) if i not in omit]
    pair_sums = {add(a, b, p) for a, b in
                 combinations_with_replacement(retained, 2)}
    actual = {sub(a, b, p) for a in pair_sums for b in pair_sums}
    directed = {sub(a,b,p):(i,j) for i,a in enumerate(sites)
                for j,b in enumerate(sites) if i != j}
    assert len(directed) == p*(p-1)
    holes = {(x,y,z) for x in range(p) for y in range(p)
             for z in range(p) if (x,y,z) not in actual}
    extra = sum(d not in directed and d[:2] != (0,0) for d in holes)
    theorem_margin = (p-2-3*sqrt(p))/4-2*len(omit)
    if theorem_margin > 0:
        assert extra == 0
    assert all((0,0,z) in holes for z in range(1,p))
    assert len({d[:2] for d in directed}) == len(directed)
    # Validate the full rook-graph implication, not just residual holes.
    for d,e in combinations(directed, 2):
        (a,b), (c,f) = directed[d], directed[e]
        assert (sub(d,e,p) in directed) == (a == c or b == f)
    return dict(p=p, deleted=sorted(omit), shifts=p**3,
                residual_native=len(holes & directed.keys()),
                vertical=p-1, other_holes=extra, analytic_margin_positive=theorem_margin > 0,
                checked_native_edge_pairs=len(directed)*(len(directed)-1)//2)


def is_b3(sites):
    sums = {}
    for tri in combinations_with_replacement(sites, 3):
        s = sum(tri)
        assert s not in sums, (s, sums.get(s), tri)
        sums[s] = tri
    return len(sums)


def verify_integer(p):
    candidates = [0, 1, 4, 13, 32, 71, 124, 218]
    old = [x for x in candidates if x < p]
    is_b3(old)
    b = 20*p
    fresh = [4*(b*b*x+b*(x*x % p)+x**3 % p)+1 for x in range(p)]
    sites = sorted([4*x for x in old]+fresh)
    assert len(set(sites)) == p+len(old)
    triples = is_b3(sites)
    price, rank = max((Fraction(a,i**3),i) for i,a in enumerate(sites,1))
    return dict(p=p, old=old, vertices=len(sites), increasing_triples=triples,
                maximum_price=str(price), attaining_rank=rank)


if __name__ == '__main__':
    script = Path(__file__).read_bytes()
    out = dict(script_sha256=hashlib.sha256(script).hexdigest(),
               field=[verify_holes(p) for p in (11,17,23,31,43)],
               integer=[verify_integer(p) for p in (17,31,47,73,97,131)])
    print(json.dumps(out, indent=2))
