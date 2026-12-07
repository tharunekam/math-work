"""Exact local counts, rational ranks and real slice integrals for the secondary switches."""
from fractions import Fraction as F
from itertools import product
import json


def rank(vectors):
    m = [list(map(F, row)) for row in vectors]
    base = 0
    for col in range(len(m[0])):
        pivot = next((i for i in range(base, len(m)) if m[i][col]), None)
        if pivot is None:
            continue
        m[base], m[pivot] = m[pivot], m[base]
        divisor = m[base][col]
        m[base] = [x/divisor for x in m[base]]
        for i, row in enumerate(m):
            if i != base:
                c = row[col]
                m[i] = [a-c*b for a,b in zip(row,m[base])]
        base += 1
    return base


def directions(pivot):
    # z is the chosen prime; u is a for pivot p, and p otherwise.
    arms = {
        'p': [(0,1),(-10,1),(30,-1)],    # a,b,c
        'a': [(0,1),(1,-10),(-1,30)],   # p,b,c
        'b': [(0,1),(1,10),(-1,20)],    # p,a,c
        'c': [(0,1),(-1,30),(-1,20)],   # p,a,b
    }[pivot]
    return [(1,0,0)] + [(z,u,0) for z,u in arms] + [(z,0,u) for z,u in arms]


def partitions(i):
    if i == 0:
        return [[1,4],[2,5],[3,6]]
    own = range(1,4) if i < 4 else range(4,7)
    far = range(4,7) if i < 4 else range(1,4)
    return [[0,*far]] + [[j] for j in own if j != i]


def local(pivot, ell):
    d = directions(pivot)
    if ell in {5,101}:
        p,a = (2,3) if ell == 5 else (1,2)
        vals = {'p':p, 'a':a,'b':a-10*p,'c':30*p-a}
        z = vals[pivot]
        u = a if pivot == 'p' else p
        assert all((x*z+y*u+w*u) % ell for x,y,w in d)
        # Every unshifted variable runs freely after clearing the fixed classes.
        return {"edge":ell**2, "pair":ell**3, "ratio":str(F(ell,ell-1))}
    fibers = [sum(all((x*z+y*u) % ell for x,y,_ in d[:4])
                  for u in range(ell)) for z in range(1,ell)]
    assert len(set(fibers)) == 1 and fibers[0] > 0
    e, pairs = sum(fibers), sum(n*n for n in fibers)
    ratio = (F(e,ell**2)*F(ell,ell-1)**4)**2/(F(pairs,ell**3)*F(ell,ell-1)**7)
    assert ratio == 1
    if ell <= 13:
        actual = sum(all((x*z+y*u+w*v)%ell for x,y,w in d)
                     for z,u,v in product(range(ell), repeat=3))
        assert actual == pairs
    return {"edge":e, "pair":pairs, "ratio":str(ratio)}


out = {}
for name in ('p','a','b','c'):
    d = directions(name)
    assert rank(d) == 3
    for i, row in enumerate(d):
        for part in partitions(i):
            span = [d[j] for j in part]
            assert rank(span+[row]) > rank(span)
    out[name] = {"rank": rank(d), "directions": d,
                 "index_partitions": [partitions(i) for i in range(7)],
                 "local": {str(p): local(name,p) for p in [2,3,5,7,11,13,17,19,23,29,31,101]}}

u,v = F(1,1000), F(1,100)
area = u*v
def diagonal(t):
    lo,hi = sorted([t*u,v])
    return lo**2*(hi-lo/3)/t**2

j = {"p":u*v*v, "a":v*u*u, "b":diagonal(10), "c":diagonal(30)}
assert sum(j.values()) == F(323,2700000000)
matched = area**2/(400*sum(j.values()))
bound = F(11,25)+F(11,15)*matched
assert matched == F(27,12920000) and bound == F(28424099,64600000)
out["real"] = {"box_area":str(area),"squared_fiber":{k:str(x) for k,x in j.items()},
               "matching":str(matched),"restricted_liminf":str(bound)}
print(json.dumps(out,indent=2))
