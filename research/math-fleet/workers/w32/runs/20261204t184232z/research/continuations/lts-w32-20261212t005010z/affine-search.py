#!/usr/bin/env python3
"""Exact shared-affine reciprocal CRT experiment. Research only."""
from itertools import product, combinations
from math import lcm, prod, gcd
from collections import Counter, defaultdict
from sympy import isprime
import json

def census(offsets):
    g=len(offsets)
    L=lcm(*(abs(i-j) for i in offsets for j in offsets if i!=j))
    M=[[0 if i==j else L//(j-i) for j in offsets] for i in offsets]
    dot=(1,0,-1,0)
    seen=defaultdict(set)
    for ds0 in product(range(4),repeat=g-1):
        ds=(0,)+ds0
        refl=tuple((-d)%4 for d in ds)
        if ds>refl: continue
        R=tuple(sum(M[i][j]*dot[(ds[i]-ds[j])%4] for j in range(g)) for i in range(g))
        seen[R].add(ds)
    counts=Counter(map(len,seen.values()))
    example=next((sorted(v) for v in seen.values() if len(v)>1),None)
    return dict(offsets=offsets,L=L,gram=sum(counts[k]*k for k in counts),symbolic=len(seen),fiber_hist=sorted(counts.items()),example=example)

def primes_for(offsets,limit=1000000):
    step=4*prod(p for p in (3,5,7,11) if len({i%p for i in offsets})==p)
    for q in range(5,limit,4):
        if all(isprime(q+step*i) for i in offsets): return q,step
    return None

def full_actual(offsets,q,t):
    p=[q+t*i for i in offsets]; Q=prod(p); w=[Q//x for x in p]; g=len(p)
    ori=[i%2 for i in range(g)]
    def points(col):
        return [(sum(w[i]*bits[i] for i in range(g)),sum(w[i]*(bits[i]^ori[i]^col) for i in range(g))) for bits in product(range(2),repeat=g)]
    A,B=points(0),points(1)
    assert len(set(A))==len(A) and len(set(B))==len(B) and not set(A)&set(B)
    D=set(); pin=[]
    for x,y in A:
        ds={(x-u)**2+(y-v)**2 for u,v in B}; D|=ds; pin.append(len(ds))
    return dict(p=p,n=len(A),K=len(D),pin_min=min(pin),pin_max=max(pin),radius_over_Q=sum(1/x for x in p))

def main():
    out=[]
    for offsets in [list(range(g)) for g in range(3,9)]+[[0,1,2,10,11,12],[0,1,2,100,101,102],[0,1,2,10,11,12,20,21,22]]:
        c=census(offsets); par=primes_for(offsets)
        if par:c['actual']=full_actual(offsets,*par)
        out.append(c)
    open('affine-results.json','w').write(json.dumps(out,indent=2)+'\n')
    out=[]
    for g,endmax in [(5,16),(6,12),(7,10)]:
        hist=Counter(); best=[]; mx=-1; count=0
        for last in range(g-1,endmax+1):
            for interior in combinations(range(1,last),g-2):
                a=(0,)+interior+(last,)
                if gcd(*a)!=1 or a>tuple(last-x for x in reversed(a)):continue
                c=census(a); saving=c['gram']-c['symbolic']; count+=1;hist[saving]+=1
                if saving>mx:mx=saving;best=[]
                if saving==mx:best.append(c)
        for c in best[:4]:
            par=primes_for(c['offsets'])
            if par:c['actual']=full_actual(c['offsets'],*par)
        out.append(dict(g=g,count=count,hist=sorted(hist.items()),best=best[:4]))
    open('search-results.json','w').write(json.dumps(out,indent=2)+'\n')
if __name__=='__main__': main()
