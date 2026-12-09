"""Exhaustive positive sorted seven-value four-subset relation search."""
from functools import cache
from itertools import combinations
from random import Random
from pathlib import Path
import sys
from eight_by_minors import minor
from math import gcd
def rays_for(rows):
    out=set()
    for I in combinations(range(7),len(rows)+1):
        v=[0]*7
        for p,i in enumerate(I):
            v[i]=(-1)**p*minor(rows,I[:p]+I[p+1:])
        g=gcd(*v)
        if g and (min(v)>=0 or max(v)<=0):
            out.add(tuple(abs(x)//g for x in v))
    return tuple(sorted(out))
def makeGroups():
    gs=[]
    for J in combinations(range(7),4):
        hs=[]
        triples=list(combinations(J,3))
        for P,M in [*[(T[:2],T[-1:]) for T in triples],[(J[0],J[3]),(J[1],J[2])],[J[:3],J[-1:]]]:
            hs.append(tuple(sum(i>=k for i in P)-sum(i>=k for i in M) for k in range(7)))
        gs.append((J,hs))
    return gs
if __name__=='__main__':
 for z in [963,1,89,7]:
    gs=makeGroups();Random(z).shuffle(gs)
    seen=set()
    def visit(rows):
        R=rays_for(rows)
        assert all(any(r[j] for r in R) for j in range(7))
        if R in seen:return
        seen.add(R)
        @cache
        def sign(h):
            s=[sum(a*b for a,b in zip(h,r)) for r in R]
            return 0 if not any(s) else 1 if min(s)<0<max(s) else -1
        good=[([h for h in hs if sign(h)==1],J) for J,hs in gs if all(sign(h)!=0 for h in hs)]
        assert good,(rows,R)
        branch,J=min(good,key=lambda x:len(x[0]))
        for h in branch:visit(rows+(h,))
    visit(())
    print(z,len(seen),flush=True)
