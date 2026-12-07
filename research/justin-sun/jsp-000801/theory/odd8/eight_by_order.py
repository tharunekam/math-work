"""Exact eight-variable proof for eight ordered positive odd integers.

Every dependence among five distinct positive odd integers has exactly four terms.
For increasing a<b<c<d the only possibilities are a+d=b+c or a+b+c=d.
Work directly with the positive successive gaps of the eight original values.
"""
from functools import lru_cache
from itertools import combinations
from math import gcd
import json

def dot(v,w):return sum(a*b for a,b in zip(v,w))

def split(rays,signs):
    zero=[r for r,s in zip(rays,signs) if s==0]
    plus=[(r,s) for r,s in zip(rays,signs) if s>0]
    minus=[(r,s) for r,s in zip(rays,signs) if s<0]
    if not plus or not minus:return ()
    candidates=set(zero)
    for u,a in plus:
        for v,b in minus:
            w=tuple(a*y-b*x for x,y in zip(u,v));g=gcd(*w)
            candidates.add(tuple(x//g for x in w))
    masks=[(sum((1<<i) for i,x in enumerate(r) if x),r) for r in candidates]
    masks.sort(key=lambda t:t[0].bit_count())
    kept=[]
    for m,r in masks:
        if not any(s&m==s for s,_ in kept):kept.append((m,r))
    allmask=0
    for m,_ in kept:allmask|=m
    if allmask!=255:return ()
    return tuple(sorted(r for _,r in kept))

def main():
    normal_for={}
    for C in combinations(range(8),4):
        values=[]
        for coeff in [(1,-1,-1,1),(1,1,1,-1)]:
            a=[0]*8
            for i,c in zip(C,coeff):a[i]=c
            values.append(tuple(sum(a[j:]) for j in range(8)))
        normal_for[C]=values
    groups=[[v for Q in combinations(J,4) for v in normal_for[Q]] for J in combinations(range(8),5)]
    stats=dict(nodes=0,split=0,independent=0,parity=0)
    terminal_gap_rays=[]
    @lru_cache(None)
    def visit(R):
        stats['nodes']+=1
        @lru_cache(None)
        def signs(v):return tuple(dot(v,r) for r in R)
        options=None
        for G in groups:
            branch=[];blocked=False
            for v in G:
                s=signs(v);lo=min(s);hi=max(s)
                if lo==hi==0:blocked=True;break
                if lo<0<hi:branch.append((v,s))
            if blocked:continue
            if not branch:stats['independent']+=1;return True
            if options is None or len(branch)<len(options):options=branch
        if options is None:
            if len(R)!=1:raise RuntimeError(('unclassified terminal cone',R))
            ray=R[0]
            if ray[0]%2 and all(x%2==0 for x in ray[1:]):raise RuntimeError(('positive odd model',R))
            terminal_gap_rays.append(ray)
            stats['parity']+=1;return True
        stats['split']+=1
        for _,s in options:
            T=split(R,s)
            if T:visit(T)
        return True
    root=tuple(tuple(int(i==j) for j in range(8)) for i in range(8))
    visit(root)
    print(json.dumps(dict(pass_all=True,**stats,terminal_gap_rays=terminal_gap_rays,cache_hits=visit.cache_info().hits)),flush=True)

if __name__=='__main__':main()
