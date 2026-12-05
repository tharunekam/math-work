"""Recheck the complete 62-cell transversal table and both sharp 61-cell witnesses."""
from itertools import product
def rows(n):
    return [(a,d) for d in range(1,(n-1)//16+1) for a in range(n-16*d)]
def hit(points,row):
    a,d=row
    return any(a<=q<=a+16*d and (q-a)%d==0 for q in points)
def triples(n):
    return [pts for pts in product(range(17),range(17,34),range(34,51)) if all(hit(pts,q) for q in rows(n))]
r62=triples(62);assert r62==[(a,a+17,a+34) for a in range(11,17)]
r61=[p for p in triples(61) if p[0]+p[2]!=2*p[1]]
assert r61==[(16,27,44),(16,33,44)]
selected=[[45,1],[28,1],[11,1],[0,3],[1,3],[2,3],[13,2],[14,2],[15,1],[30,1],[18,2],[1,2],[17,2],[0,2]]
assert [p for p in product(range(17),range(17,34),range(34,51)) if all(hit(p,q) for q in selected)]==r62
print(r62,r61)
