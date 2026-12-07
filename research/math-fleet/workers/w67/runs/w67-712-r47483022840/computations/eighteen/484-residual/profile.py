"""Relaxed marked-vertex profiles for E484/A113 on eighteen vertices."""
from collections import Counter
from functools import lru_cache
import json
from pathlib import Path
P=Path(__file__).resolve().parent
@lru_cache(None)
def hist(m,low,s,q):
    if not m:return [()] if s==q==0 else []
    if q<0 or s*s>m*q or s<m*low:return []
    return [(u,)+tail for u in range(low,1+int(q**0.5)) for tail in hist(m-1,u,s-u,q-u*u)]
@lru_cache(None)
def selections(xs):
    dp=[{0}]+[set() for _ in xs]
    for j,u in enumerate(xs):
        for a in range(j,-1,-1):dp[a+1].update(v+u for v in dp[a])
    return dp
def domain(H,U,u):
    xs=list(U);xs.remove(u);s=selections(tuple(xs))
    for b in range(2,13):
        incoming=11-b-u
        if not 0<=incoming<18:continue
        arc=96+b
        for S in s[incoming]:
            for g in range(13):
                h=5*b-14-u*(u+1)//2-S-g
                if not 0<=h<=H:continue
                e=404-g
                if e+3*arc>710 or e-(H-h)>383 or e>404:continue
                if 2*e+arc>909:continue
                if e==404 and arc>101 or e==403 and arc>102:continue
                yield b,h,g,S
def run(H):
    totals=Counter();bounds=set()
    for U in hist(18,-5,5,69-2*H):
        D={u:sorted(set(domain(H,U,u))) for u in set(U)}
        if any(not v for v in D.values()):continue
        profile={u:sorted(set((w[0],w[1],w[2]) for w in v)) for u,v in D.items()}
        # Aggregate the signed-incoming potential as well: Σ_i S_i = Σ_j d_j u_j.
        # Its exact sum is 6Σu+Σu². Every chosen row enforces the local identity
        # so fixing the other three global totals already enforces this one.
        @lru_cache(None)
        def possible(i,b,h,g):
            if min(b,h,g)<0:return False
            if i==18:return b==h==g==0
            if b<sum(min(t[0] for t in profile[x]) for x in U[i:]):return False
            if g<sum(min(t[2] for t in profile[x]) for x in U[i:]):return False
            return any(possible(i+1,b-a,h-z,g-y) for a,z,y in profile[U[i]])
        if possible(0,80,3*H,12):
            totals['feasible_outdegree_histograms']+=1;bounds.update(U)
        totals['tested_histograms']+=1
    return {'holes':H,**totals,'surviving_outdegree_deviations':sorted(bounds)}
if __name__=='__main__':
    for h in range(25,33):print(json.dumps(run(h)),flush=True)
