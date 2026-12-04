"""Shared exact signed weighted-Boolean decision graph encoding."""
from math import gcd
from functools import cache

def add_equations(cnf,pool,one,var,equations):
    total_states=0
    for ws,needed in equations:
        left=list(ws);ordered=[]
        while len(left)>1:
            g=gcd(*(ws[e]for e in left));candidates=[]
            for prime in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131):
                batch=[e for e in left if (ws[e]//g)%prime]
                if 0<len(batch)<len(left):candidates.append(batch)
            if not candidates:break
            batch=min(candidates,key=len);ordered.extend(sorted(batch,key=lambda e:-abs(ws[e])));S=set(batch);left=[e for e in left if e not in S]
        ordered+=sorted(left,key=lambda e:-abs(ws[e]))
        n=len(ordered);lo=[0]*(n+1);hi=lo.copy();G=lo.copy()
        for i in reversed(range(n)):
            d=ws[ordered[i]];lo[i]=lo[i+1]+min(d,0);hi[i]=hi[i+1]+max(d,0);G[i]=gcd(G[i+1],d)
        @cache
        def bdd(i,r):
            if i==n:return one if r==0 else -one
            if not lo[i]<=r<=hi[i] or r%G[i]:return -one
            e=ordered[i];v=var[e];a=bdd(i+1,r);b=bdd(i+1,r-ws[e])
            if a==b:return a
            z=pool.id();cnf.extend([[-z,v,a],[-z,-v,b],[z,v,-a],[z,-v,-b]]);return z
        cnf.append([bdd(0,needed)]);total_states+=bdd.cache_info().currsize;bdd.cache_clear()
    return total_states
