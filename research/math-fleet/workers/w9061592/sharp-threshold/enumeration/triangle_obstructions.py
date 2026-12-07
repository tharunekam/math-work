"""Verify a 17-row integer certificate ruling out all 55 other pentagons."""
from itertools import combinations
from math import gcd
from functools import reduce
import json

points=[(0,0),(3,14),(5,3),(6,4),(7,1),(8,7),(12,2),(15,2)]
# Coordinates are indexed 0..7. The distinguished index is interior.
rows=[("0126",2),("0136",3),("0147",4),("0236",2),("0237",2),
      ("0245",2),("0345",3),("0567",6),("1234",3),("1236",3),
      ("1257",5),("1357",5),("1456",5),("2345",3),("2357",3),
      ("2467",6),("3467",6)]
def cross(p,q,r):
    a,b=points[p];c,d=points[q];e,f=points[r]
    return (c-a)*(f-b)-(d-b)*(e-a)
receipt=[];masks=[]
for word,p in rows:
    q=set(map(int,word));a,b,c=sorted(q-{p});masks.append(q)
    t=[cross(p,b,c),cross(a,p,c),cross(a,b,p)]
    assert all(x*cross(a,b,c)>0 for x in t)
    co=[abs(x)//reduce(gcd,map(abs,t)) for x in t]
    for d in range(2):
        assert sum(l*points[i][d] for i,l in zip((a,b,c),co))==sum(co)*points[p][d]
    receipt.append({'inside_point':p,'triangle':[a,b,c],'positive_barycentric_weights':co})
survivors=[q for q in combinations(range(8),5) if not any(m<=set(q) for m in masks)]
assert survivors==[(0,1,2,3,5)]
print(json.dumps({'obstructions':receipt,'uncovered_fives':survivors,'excluded_five_count':55},indent=2))
