#!/usr/bin/env python3
"""Validate reported cases against full signed simplex incidence matrices."""
from collections import Counter
from itertools import combinations
from math import comb, isqrt
import json
import sys
from sympy import Matrix
from enumerate import classify


def incidence(face):
    return {face[:i]+face[i+1:]: (-1)**i for i in range(len(face))}


def rank_two(columns):
    reduced = {}
    for c in columns:
        while c:
            head = c & -c
            if head not in reduced:
                reduced[head] = c
                break
            c ^= reduced[head]
    return len(reduced)


def rank_prime(columns, p):
    # Work by sparse column operations in the entire unprojected chain group.
    basis = {}
    for c in columns:
        x = {f: a % p for f,a in c.items()}
        while x:
            h = min(x)
            a = x[h]
            if h not in basis:
                u = pow(a, -1, p)
                basis[h] = {f:(v*u) % p for f,v in x.items()}
                break
            for f,v in basis[h].items():
                b = (x.get(f, 0)-a*v) % p
                if b: x[f] = b
                else: x.pop(f, None)
    return len(basis)


def triangular_minor(rows, columns):
    # Peel singleton columns, opposite to the search's singleton rows.
    supports = [set(i for i,r in enumerate(rows) if r in c) for c in columns]
    assert len(rows) == len(columns)
    while supports:
        pos = next(i for i,s in enumerate(supports) if len(s)==1)
        r, = supports.pop(pos)
        for s in supports:
            s.discard(r)


verts = range(9)
tets = list(combinations(verts,4))
tris = list(combinations(verts,3))
edges = list(combinations(verts,2))
boundary = {t:incidence(t) for t in tets+tris}
edge_index = {s:i for i,s in enumerate(edges)}
tri_index = {s:i for i,s in enumerate(tris)}
full_bits = {s:sum(1 << (tri_index if len(s)==4 else edge_index)[t] for t in b)
             for s,b in boundary.items()}
assert rank_two(full_bits[f] for f in tets) == comb(8,3) == 56
assert rank_two(full_bits[f] for f in tris) == comb(8,2) == 28


def perm(f,a,b,c):
    return tuple(sorted((a*x+b)%7 if x<7 else 7+(x-7+c)%2 for x in f))


groups = sorted({tuple(sorted(perm(f,1,b,0) for b in range(7))) for f in tets})
assert len(groups)==18
label = {f:j for j,g in enumerate(groups) for f in g}
maps = {tuple(label[perm(g[0],a,b,c)] for g in groups)
        for a in range(1,7) for b in range(7) for c in range(2)}
assert len(maps)==12
with open(sys.argv[1]) as stream:
    hard = json.load(stream)["certificates"]

remaining = set(range(1<<18))
total = Counter()
checked_hard = set()
for mask in range(1<<18):
    if mask not in remaining: continue
    part = [i for i in range(18) if mask>>i & 1]
    copies = {sum(1<<m[i] for i in part) for m in maps}
    assert copies <= remaining
    remaining -= copies
    forced = [f for i in part for f in groups[i]]
    n = len(forced)
    outcome, tag = classify(mask)
    if outcome == "unresolved":
        checked_hard.add(str(mask))
        outcome, *payload = hard[str(mask)]
        if outcome == "top_kernel":
            p, expected = payload
            assert p>1 and all(p%d for d in range(2,isqrt(p)+1))
            assert rank_prime((boundary[f] for f in forced),p)==expected<n
        else:
            assert outcome=="unit"
            apex,row_ids = payload
            chart = [t for t in tris if apex not in t]
            rows = [chart[i] for i in row_ids]
            assert len(set(rows))==len(rows)==n
            a = Matrix([[boundary[f].get(r,0) for f in forced] for r in rows])
            assert abs(a.det(method="domain-ge"))==1
    elif outcome.startswith("cone_"):
        apex = int(outcome[-1])
        chart = [t for t in tris if apex not in t]
        rows = [t for i,t in enumerate(chart) if tag>>i & 1]
        triangular_minor(rows,[boundary[f] for f in forced])
    elif outcome == "top_dimension":
        assert n>56
    elif outcome == "top_kernel_mod2":
        assert rank_two(full_bits[f] for f in forced)<n
    else:
        support = {t for f in forced for t in boundary[f]}
        if outcome=="triangle_count":
            assert len(support)>28+n
        else:
            assert outcome=="middle_homology_mod2"
            assert len(support)-rank_two(full_bits[t] for t in support)>n
    total[outcome] += len(copies)
assert not remaining and checked_hard==set(hard) and sum(total.values())==262144
print(json.dumps(dict(sorted(total.items()))))
