"""Exhaust the two signed four-subsets of F_11 independently of any STS13 table."""
from collections import Counter
from itertools import combinations

def affine(s, a, b):
    return frozenset((a*x+b)%11 for x in s)
def normalized(s):
    return min(tuple(sorted(affine(s,1,b))) for b in range(11))

quads = [frozenset(x) for x in combinations(range(11),4)]
all_signed = overlapping = single_triple_orbit = 0
orbits = Counter()
classes = {}
for plus in quads:
    for minus in quads:
        if plus & minus:
            continue
        all_signed += 1
        overlap = [(plus & affine(plus,1,d)) | (minus & affine(minus,1,d)) for d in range(1,6)]
        if any(len(q)>3 for q in overlap):
            continue
        overlapping += 1
        triples = {normalized(q) for q in overlap if len(q)==3}
        if len(triples) <= 1:
            single_triple_orbit += 1
        assert len(triples) >= 2
        key = min(tuple(sorted((tuple(sorted(affine(plus,a,b))),
                                tuple(sorted(affine(minus,a,b))))))
                  for a in range(1,11) for b in range(11))
        orbits[key] += 1
        if key not in classes:
            classes[key] = sorted(triples)
assert (all_signed,overlapping,single_triple_orbit)==(11550,3300,0)
assert len(orbits)==15 and set(orbits.values())=={220}
print("ordered assignments",all_signed,"bounded overlap",overlapping,"compatible",single_triple_orbit)
print("affine and sign-interchange classes",len(orbits),"each of size",min(orbits.values()))
for k in sorted(classes):
    plus,minus = map(frozenset,k)
    overlap = [(plus & affine(plus,1,d)) | (minus & affine(minus,1,d)) for d in range(1,6)]
    print(sorted(plus),sorted(minus),[len(q) for q in overlap],
          sorted({normalized(q) for q in overlap if len(q)==3}))
