"""Enumerate every bounded pair of coefficients for two linked square completions."""
import argparse
import json
from math import gcd, isqrt
import numpy as np
from sympy import primerange

def kernels(slope, bound):
    values = np.arange(bound+1, dtype=np.uint64)*slope+1
    for prime in primerange(2,isqrt(slope*bound+1)+1):
        p=int(prime)
        if slope%p==0:
            continue
        square=p*p
        modulus=square
        while modulus<=slope*bound+1:
            first=(-pow(slope,-1,modulus))%modulus
            if first<=bound:
                values[first::modulus]//=square
            modulus*=square
    return values

def pairs(t, bound):
    h=64*t**3-80*t**2+24*t-1
    s=(h+1)//4
    m,n=t-1,s-1
    u=kernels(m,bound)
    v=kernels(n,bound)
    gu=np.gcd(u,u[1])
    gv=np.gcd(v,v[1])
    want_u=(u//gu)*(u[1]//gu)
    want_v=(v//gv)*(v[1]//gv)
    # Hash only locate candidates. Exact equality tests below handle all collisions.
    def hashes(x,y):
        return (np.uint64(11400714819323198485)*x)^(np.uint64(13787848793156543929)*y)
    lookup=hashes(u,v)
    order=np.argsort(lookup)
    keys=lookup[order]
    target=hashes(want_u,want_v)
    permitted=(want_u<=1+bound*m)&(want_v<=1+bound*n)
    idx=np.flatnonzero(permitted)
    lo=np.searchsorted(keys,target[idx],side='left')
    hi=np.searchsorted(keys,target[idx],side='right')
    answer=[]
    for j in np.flatnonzero(lo<hi):
        a=int(idx[j])
        if a==0:
            continue
        for pos in range(lo[j],hi[j]):
            b=int(order[pos])
            if b<=a or want_u[a]!=u[b] or want_v[a]!=v[b]:
                continue
            cs=[c for c in (1,h*h) if c not in (a,b)]
            for c in cs:
                for x in (m,n):
                    q=(1+a*x)*(1+b*x)*(1+c*x)
                    assert isqrt(q)**2==q
            if cs:
                answer.append(dict(a=a,b=b,completions=cs))
    return dict(t=t,m=m,n=n,bound=bound,pairs=answer)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('lo',type=int)
    p.add_argument('hi',type=int)
    p.add_argument('bound',type=int)
    args=p.parse_args()
    for t in range(args.lo,args.hi+1):
        print(json.dumps(pairs(t,args.bound),separators=(',',':')),flush=True)
