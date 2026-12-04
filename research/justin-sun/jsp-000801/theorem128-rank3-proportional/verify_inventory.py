#!/usr/bin/env python3
"""Independent primitive triple inventory by exterior cross products."""
from itertools import combinations, product
from math import gcd
from replay import inventory

rows=[r for r in product(range(-3,4),repeat=3) if any(r)]
tern=[r for r in product((-1,0,1),repeat=3) if any(r)]
ws=set()
for r,s in combinations(rows,2):
    v=(r[1]*s[2]-r[2]*s[1],r[2]*s[0]-r[0]*s[2],r[0]*s[1]-r[1]*s[0])
    g=gcd(*v)
    if not g: continue
    v=tuple(sorted(abs(x)//g for x in v))
    if not all(x%2 for x in v) or len(set(v))<3: continue
    if any(sum(x*y for x,y in zip(v,t))==0 for t in tern): continue
    ws.add(v)
assert sorted(ws)==inventory()
assert len(ws)==20
print(len(ws),sorted(ws))
