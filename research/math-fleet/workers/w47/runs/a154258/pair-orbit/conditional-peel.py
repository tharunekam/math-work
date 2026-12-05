"""Exact conditional peeling by the admissible base pair modulo 6.
Usage: python conditional-peel.py 1500 sparse-1500-193.log
The earlier unconditional groups must be independently verified first.
"""
from math import gcd, lcm, isqrt
from fractions import Fraction
from functools import lru_cache
import numpy as np
import sys

B=int(sys.argv[1])
ps=[p for p in range(3,B+1,2) if all(p%d for d in range(3,isqrt(p)+1,2))]
def cycle(p):
    a,b=0,1
    v=[]
    while not v or (a,b)!=(0,1):
        v.append(a)
        a,b=b,(a+b)%p
    return np.array(v,dtype=np.int64)
vs={p:cycle(p) for p in ps}

@lru_cache(None)
def peaks(p,g):
    v=vs[p]
    T=len(v)
    h=gcd(g,6)
    i=np.arange(T,dtype=np.int64)
    keys=(((i[:,None]%g)*g+i[None,:]%g)*p+(v[:,None]+v[None,:]**2)%p).ravel()
    keys.sort()
    cuts=np.r_[0,np.flatnonzero(keys[1:]!=keys[:-1])+1,len(keys)]
    codes=keys[cuts[:-1]]//p
    m=np.zeros(h*h,dtype=np.int64)
    np.maximum.at(m,((codes//g)%h)*h+(codes%g)%h,np.diff(cuts))
    return m.reshape(h,h)

def powers(T):
    r=[]
    for q in range(2,T+1):
        if T%q or any(q%d==0 for d in range(2,isqrt(q)+1)):
            continue
        h=q
        while T%h==0:
            r.append(h)
            h*=q
    return r

core=list(map(int,next(s for s in open(sys.argv[2]) if s.startswith('core:')).split()[1:]))
for parity in [0,1]:
    rem=core[:]
    cells=[(s,t) for s in range(6) for t in range(6)
           if (s%3 or t%3) and ((s%3!=0)^(t%3!=0))!=parity]
    while True:
        best=None
        for h in sorted({h for p in rem for h in powers(len(vs[p]))}):
            cut=[p for p in rem if len(vs[p])%h==0]
            keep=[p for p in rem if p not in cut]
            L=lcm(6,*(len(vs[p]) for p in keep))
            terms=[]
            for p in cut:
                T=len(vs[p])
                g=gcd(T,L)
                d=T//g
                M=peaks(p,g)
                k=len(M)
                terms.append([Fraction(int(M[s%k,t%k]),d*d) for s,t in cells])
            val=max(map(sum,zip(*terms)))
            if val<1 and (best is None or len(cut)>len(best[0])):
                best=(cut,keep,val,h)
        if best is None:
            break
        cut,rem,val,h=best
        print('parity',parity,'peel',h,val,cut,flush=True)
    print('parity',parity,'conditional core',len(rem),rem,flush=True)
