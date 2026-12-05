"""Local integral congruences for the two exceptional split models."""
from itertools import product
from math import gcd,isqrt
import json

def support(n):
    ps=[];p=2
    while p*p<=n:
        if n%p==0:
            ps.append(p)
            while n%p==0:n//=p
        p+=1
    return ps+([n] if n>1 else [])

def divisors(ds):
    out=[1]
    for p in ds:out += [r*p for r in out]
    return out

def candidates(A,B):
    ds=[set(divisors(support(k))) for k in (A*B,A*(B-A),B*(B-A))]
    out=[]
    for a,b in product(ds[0],ds[1]):
        c=a*b//gcd(a,b)**2
        if c in ds[2]:
            out += [(a,b,c),(-a,-b,c)]
    return sorted(out)

def local(A,B,mod,candidates):
    sq={v*v%mod for v in range(mod)}
    by_d={d:{d*s%mod for s in sq} for t in candidates for d in t}
    residues=[(u,(u+A*v*v)%mod,(u+B*v*v)%mod) for v in range(mod) for u in range(mod) if gcd(gcd(u,v),mod)==1]
    return [t for t in candidates if any(r in by_d[t[0]] and s in by_d[t[1]] and w in by_d[t[2]] for r,s,w in residues)]

def solve(A,B):
    cs=candidates(A,B);size=len(cs)
    stages=[]
    for M in [64,81,125,49,128,243]:
        cs=local(A,B,M,cs)
        stages.append([M,len(cs)])
        if len(cs)<=4:break
    return {'root_gaps':[A,B],'candidate_count':size,'local_stages':stages,'surviving_square_classes':cs}
if __name__=='__main__':
    print(json.dumps([solve(5,32),solve(81,256)],indent=2))
