#!/usr/bin/env python3
"""Replay actual anchored distances by independent split product factorization."""
import json
from itertools import product
from math import prod,isqrt

def times(a,b):
    x,y=a;u,v=b
    return x*u-y*v,x*v+y*u

def fac(p):
    for y in range(2,isqrt(p)+1,2):
        x=isqrt(p-y*y)
        if x*x+y*y==p and x%2:return (x,y)
    raise AssertionError(p)
def norm(x): return x[0]**2+x[1]**2

def run(row):
    m,r,E,P=row['m'],row['r'],row['rows'],row['primes']; Q=prod(P)
    F=[fac(p) for p in P]; cols=list(range(1,m+1)) if row['mode']=='simplex' else [1<<(i%r) for i in range(m)]
    witness={}; factorchecks=0
    for t in product(*E):
        for s in range(m+1):
            z=w=U=v=v0=(1,0); D=[]; outside=[]
            for k,(p,(x,y)) in enumerate(zip(P,F)):
                i,j=divmod(k,m); bit=(s&cols[j]).bit_count()%2; full=(t[i]==j+1)
                a=(p,0) if full else (x,y); b=a if not bit or full else (x,-y)
                z=times(z,a);w=times(w,b)
                if bit:
                    D.append(k) if full else None
                    v=times(v,a);v0=times(v0,b)
                else:
                    U=times(U,a)
                    if full:outside.append(k)
            val=((z[0]+w[0])**2+(z[1]+w[1])**2)//4
            residual=((v[0]+v0[0])**2+(v[1]+v0[1])**2)//4
            assert val==norm(U)*residual and residual>0
            assert val not in witness,(t,s,witness.get(val)); witness[val]=(t,s)
            # Direct divisibility decodes the support and all full slots in D.
            for k,p in enumerate(P):
                j=k%m; bit=(s&cols[j]).bit_count()%2
                assert (val%p==0)==(not bit or k in D);factorchecks+=1
    assert len(witness)==row['n']
    return dict(n=row['n'],mode=row['mode'],distinct_anchored=len(witness),support_tests=factorchecks)
if __name__=='__main__':
    rows=[run(json.loads(x)) for x in open('results.jsonl')]
    print(json.dumps(rows,indent=2))
