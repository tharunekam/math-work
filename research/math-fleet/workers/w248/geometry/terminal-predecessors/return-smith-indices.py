"""Exact determinantal divisors and backwards marked exceptional lines."""
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations,product
from math import gcd
from pathlib import Path
import json

spec=spec_from_file_location('torus',Path(__file__).with_name('torus-types.py'))
torus=module_from_spec(spec)
spec.loader.exec_module(torus)

def determinant(m):
    if len(m)==1:
        return m[0][0]
    return sum((-1)**i*x*determinant([row[:i]+row[i+1:] for row in m[1:]])
               for i,x in enumerate(m[0]) if x)

def det_divisor(rows,rank):
    common=0
    for rid in combinations(range(len(rows)),rank):
        for cid in combinations(range(4),rank):
            common=gcd(common,determinant([[rows[i][j] for j in cid] for i in rid]))
            if common==1:
                return 1
    assert common>0
    return common

def primitive(x):
    d=gcd(*x)
    if next(i for i in x if i)<0:
        d=-d
    return tuple(q//d for q in x)

S=(0,-1,1,0)
T=(1,1,0,1)
types=[(2,1,1,1),(2,-1,-1,1),(3,-1,1,0),(3,1,-1,0)]
choices=[b for a in types for b in (a,torus.inv(a))]
line_set=set()
counts={}
for a,c in combinations(types,2):
    for b,d in product(choices,repeat=2):
        matrix=torus.equations(a,b)+torus.equations(c,d)
        z=torus.kernel(matrix)
        rank=3 if z else 4
        delta=det_divisor(matrix,rank)
        key=f'{rank}-{delta}'
        counts[key]=counts.get(key,0)+1
        if z:
            for m in [torus.mul(z,S),torus.mul(z,T),torus.mul(z,torus.inv(T)),
                      torus.mul(T,z),torus.mul(torus.inv(T),z)]:
                line_set.add(primitive(m))
print(json.dumps(dict(rank_and_index=counts,total_systems=sum(counts.values()),
                      max_index=max(int(k.split('-')[1]) for k in counts),
                      source_lines=len(line_set),lines=sorted(line_set)),separators=(',',':')))
