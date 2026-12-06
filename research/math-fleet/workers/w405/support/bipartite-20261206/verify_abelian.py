"""Independent finite audit of the abelian three-offset C4/C8 criterion.
The proof in README.md applies to all abelian groups; this is a regression test.
"""
from itertools import product, combinations
from collections import Counter
from pathlib import Path
import json

REL = [(u,v) for u in range(-4,5) for v in range(-4,5)
       if (u or v) and max(abs(u),abs(v),abs(u+v)) <= 4]
BALL = [(u,v) for u in range(-2,3) for v in range(-2,3)
        if max(abs(u),abs(v),abs(u+v)) <= 2]
assert len(REL)==60 and len(BALL)==19
assert {(u-x,v-y) for u,v in BALL for x,y in BALL} == set(REL)|{(0,0)}

def audit(moduli, max_pairs=None):
    pts=list(product(*(range(n) for n in moduli)))
    zero=pts[0]
    def add(x,y):return tuple((i+j)%m for i,j,m in zip(x,y,moduli))
    def neg(x):return tuple(-i%m for i,m in zip(x,moduli))
    def lin(u,v,a,b):return tuple((u*i+v*j)%m for i,j,m in zip(a,b,moduli))
    def has_cycle(S,k):
        steps=[S,tuple(neg(s) for s in S)]
        def dfs(side,x,seen,depth):
            if depth==k-1:return any(add(x,s)==zero for s in steps[side])
            for s in steps[side]:
                y=add(x,s); q=(1-side,y)
                if q not in seen and dfs(1-side,y,seen|{q},depth+1):return True
            return False
        return dfs(0,zero,{(0,zero)},0)
    good=[]; count=0
    for a,b in combinations(pts[1:],2):
        S=(zero,a,b)
        # Actual simple-cycle search, independent of the linear relation predicate.
        actual=not(has_cycle(S,4) or has_cycle(S,8))
        predicted=all(lin(u,v,a,b)!=zero for u,v in REL)
        assert actual==predicted,(moduli,a,b,actual,predicted)
        if actual:good.append((a,b))
        count+=1
    return {'moduli':moduli,'pairs':count,'good':len(good),'examples':good[:3]},good

rows=[]
for n in range(3,41):
    row,good=audit((n,)); rows.append(row)
    if n<19 or n==20: assert not good
    if n==19:
        assert len(good)==18
        assert all((b[0]*pow(a[0],-1,19))%19 in (8,12) for a,b in good)
    if n>=21: assert ((1,),(5,)) in good
for moduli in [(2,2),(2,3),(2,4),(2,5),(2,6),(3,3),(3,4),(3,5),(4,4),(2,10),(2,2,5),(2,2,2),(3,3,3),(5,5),(4,6),(6,6)]:
    row,good=audit(moduli);rows.append(row)
    if row['moduli'] in [(2,10),(2,2,5)]:assert not good
print(json.dumps({'ball_size':len(BALL),'relations':len(REL),'total_pairs':sum(r['pairs'] for r in rows),'groups':len(rows),'results':rows},indent=2))
