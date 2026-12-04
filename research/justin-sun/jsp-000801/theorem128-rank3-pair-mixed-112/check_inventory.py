from itertools import product
from math import gcd
from pathlib import Path
import sys

def can_lift(q, complementary=False):
    # Every nonzero integer image on the rational line of primitive q is an integer multiple.
    bounds=(15,9,3,3)
    limit=min(b//abs(x) for b,x in zip(bounds,q) if x)
    for k in range(1,limit+1):
        for u in range(-3,4):
            t=k*q[0]+u
            v=k*q[1]+2*u
            if abs(v)<=3 and (t==0 if complementary else abs(t)<=12):
                return True
    return False

inventory=set()
for q in product(range(-15,16),range(-9,10),range(4),range(4)):
    if not any(q) or q[2]>q[3] or next(x for x in q if x)<0: continue
    if gcd(*q)!=1 or sum(q)%2: continue
    if can_lift(q): inventory.add(q)
assert len(inventory)==1041
rows={tuple(map(int,l.split()[:4])):l.split()[-1] for l in Path(sys.argv[1]).read_text().splitlines()}
assert set(rows)==inventory
for q,verdict in rows.items():
    if verdict=='degenerate': continue
    assert (verdict=='complement')==can_lift(q,True),(q,verdict)
print('Exact inverse-lift inventory: 1041 keys; complementary classification verified on all 1000 nondegenerate cases.')
