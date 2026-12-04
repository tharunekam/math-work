"""All two-component edge labellings of a tetrahedron and the primitive candidate type sets."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd
import json

TYPES = [(i,j) for i in range(4) for j in range(-3,4)
         if 0 < abs(i) + abs(j) <= 3 and (i > 0 or j > 0)]
EDGE = [(0,0),(1,0),(-1,0),(0,1),(0,-1)]


def face(x,y,z):
    return (x[0] - y[0] + z[0], x[1] - y[1] + z[1])


def orient(x):
    if x in TYPES:
        return TYPES.index(x),1
    return TYPES.index(tuple(-i for i in x)),-1


def determinant(a,b):
    return a[0]*b[1]-a[1]*b[0]


def rank(rows):
    pivots = {}
    for raw in rows:
        row = list(map(Fraction,raw))
        for i,p in sorted(pivots.items()):
            if row[i]:
                q = row[i]
                row = [a-q*b for a,b in zip(row,p)]
        if any(row):
            i = next(i for i,x in enumerate(row) if x)
            p = row[i]
            pivots[i] = [a / p for a in row]
    return len(pivots)


def run():
    rels = set()
    for ab,ac,ad,bc,bd,cd in product(EDGE,repeat=6):
        faces = [face(cd,bd,bc),face(cd,ad,ac),face(bd,ad,ab),face(bc,ac,ab)]
        relation = [0]*len(TYPES)
        support = set()
        for column,sign in zip(faces,(1,-1,1,-1)):
            if column != (0,0):
                i,orientation = orient(column)
                support.add(i)
                relation[i] += sign*orientation
        first = next((x for x in relation if x),0)
        if first < 0:
            relation = [-x for x in relation]
        if first:
            rels.add((tuple(sorted(support)),tuple(relation)))
    counts = Counter()
    survivors = []
    for bits in product((False,True),repeat=len(TYPES)):
        ids = [i for i,b in enumerate(bits) if b]
        ds = [abs(determinant(TYPES[i],TYPES[j])) for i,j in combinations(ids,2)]
        if 1 in ds or gcd(*ds) != 1:
            continue
        counts['primitive_sets_without_unit'] += 1
        sub = {tuple(v[i] for i in ids) for S,v in rels if all(bits[i] for i in S)}
        r = rank(sorted(sub))
        if r == len(ids)-2:
            survivors.append(dict(types=[TYPES[i] for i in ids],
                                  nonzero_relation_types=sorted(sub),relation_rank=r))
        else:
            counts['insufficient_tetrahedral_relation_rank'] += 1
    assert len(survivors) == 1
    assert len(survivors[0]['nonzero_relation_types']) == survivors[0]['relation_rank'] == 4
    return dict(type_order=TYPES,assignments=len(EDGE)**6,
                candidate_type_sets=2**len(TYPES),tetrahedral_relation_records=len(rels),
                counts=dict(counts),survivors=survivors)


if __name__ == '__main__':
    print(json.dumps(run(),indent=2))
