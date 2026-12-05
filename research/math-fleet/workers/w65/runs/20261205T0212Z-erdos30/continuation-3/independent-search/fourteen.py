"""Find a 14-mark four-line construction by exact matching along a ruler walk."""
from collections import deque
from functools import lru_cache
from itertools import combinations
from math import gcd
import json
from search import bose, charts, optimize, sidon

SEED=(0,4,6,20,35,52,59,77,78,86,89,99,122,127)
N=144
W=36

@lru_cache(None)
def masks(q):
    V=q*q-1
    return [[sum(1<<((s*x+t)%V) for x in d) for s in (1,-1) for t in range(V)] for u,d in charts(q)]

@lru_cache(None)
def feasible(q,points):
    v=q*q-1
    mask=sum(1<<d for d in {x%v for x in points})
    return sum(1<<i for i,rows in enumerate(masks(q)) if any((row&mask)==mask for row in rows))


def find_cover(xs):
    for shift in range(N-xs[-1]):
        S=[x+shift for x in xs]
        # Arbitrary phase implies global shift only affects quarter membership.
        bins=[[x for x in S if j*W<=x<(j+1)*W] for j in range(4)]
        bins=[tuple(x-y[0] for x in y) if y else tuple() for y in bins]
        for q in (5,7,11,13,17,19,23):
            a=[feasible(q,row) for row in bins]
            if all(a) and not a[0]&a[1]&a[2]&a[3]:
                row=optimize(6,q,S)
                assert row['independent']==14 and row['common']<14
                return dict(q=q,shift=shift,source=S,**row)
    return None


def neighbors(A):
    for i,j in combinations(range(len(A)),2):
        pts=tuple(x for t,x in enumerate(A) if t not in (i,j))
        used=sum(1<<(y-x) for x,y in combinations(pts,2))
        avail=[]
        for z in range(N):
            if z in pts:continue
            new=0
            for x in pts:
                bit=1<<abs(z-x)
                if (new|used)&bit:break
                new|=bit
            else:
                avail.append((z,new))
        for (z,d),(w,e) in combinations(avail,2):
            if d&e or ((used|d|e)>>(w-z))&1:continue
            S=sorted(pts+(z,w))
            yield tuple(x-S[0] for x in S)
    for j in range(1,len(A)):
        for inc in range(1,N-A[-1]):
            B=A[:j]+tuple(x+inc for x in A[j:])
            if sidon(B):
                yield B


def singer13():
    # Explicit polynomial basis for F_(13^3).
    p=13;v=p*p+p+1
    a,b=next((a,b) for a in range(p) for b in range(1,p)
             if all((x**3+a*x+b)%p for x in range(p)))
    def mul(x,y):
        u=[x%p,x//p%p,x//(p*p)]
        w=[y%p,y//p%p,y//(p*p)]
        z=[0]*5
        for i,t in enumerate(u):
            for j,r in enumerate(w):z[i+j]+=t*r
        for k in [4,3]:
            z[k-2]-=a*z[k];z[k-3]-=b*z[k]
        return sum((z[i]%p)*p**i for i in range(3))
    for g in range(p,p**3):
        powers=[];x=1
        while not powers or x!=1:
            powers.append(x);x=mul(x,g)
        if len(powers)==p**3-1:break
    D=tuple([0]+[powers.index(p+x)%v for x in range(p)])
    assert len(set((x-y)%v for x in D for y in D if x!=y))==v-1
    return v,D


def starting_rulers():
    yield SEED
    for v,D in [singer13()]+[(q*q-1,bose(q)) for q in (13,17,19,23)]:
        for u in range(1,v):
            if gcd(u,v)>1:continue
            for a in D:
                arc=sorted(x for x in ((u*(b-a))%v for b in D) if x<N)
                for xs in combinations(arc,14):
                    if not xs[0]:yield xs


def run(limit=8000):
    assert sidon(SEED)
    queue=deque(dict.fromkeys(starting_rulers()));seen=set(queue);tested=0
    num_seeds=len(seen)
    while queue and tested<limit:
        A=queue.popleft();tested+=1
        out=find_cover(A)
        if out is not None:return dict(initial_rulers=num_seeds,tested_rulers=tested,discovered_rulers=len(seen),witness=out)
        for B in neighbors(A):
            if B not in seen:seen.add(B);queue.append(B)
    return dict(initial_rulers=num_seeds,tested_rulers=tested,discovered_rulers=len(seen),witness=None)


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
