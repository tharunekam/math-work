"""Exhaustive exact sparse expansion of full-chain L−Z in small dimensions."""
import argparse
from functools import reduce
from operator import mul
import json
import time
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ


def audit(n):
    start=time.monotonic()
    R,*ys=ring(','.join(f'y{i}' for i in range(n)),ZZ)
    X=[sum(ys[:i+1],R.zero) for i in range(n)]
    r=2*n-2
    T=sum((x**n for x in X),R.zero)
    A=(2**n*n*r)*T**(r-1)
    def prod(xs):return reduce(mul,xs,R.one)
    def h(a,b,j):return sum((a**i*b**(j-i) for i in range(j+1)),R.zero)
    for k in range(n-1):
        a,b=X[k:k+2]
        other=X[:k]+X[k+2:]
        P=prod(other)
        H=prod(c**r+(a*b*prod(other[:i]+other[i+1:]))**2 for i,c in enumerate(other))
        L=A*h(a,b,n-2)
        Z=2*n**(r+1)*P**2*h(a,b,r)*H
        negative=sorted(((m,int(v-Z.get(m,0))) for m,v in L.items() if v<Z.get(m,0)), key=lambda p:(sum(p[0][1:]),p[0]))
        negative+=sorted(((m,-int(v)) for m,v in Z.items() if m not in L))
        ratio=max(((v/L[m],m) for m,v in Z.items() if m in L),default=(0,()))
        bad=negative[0] if negative else None
        best=ratio[1]
        print(json.dumps(dict(n=n,k=k,count=len(L),negative=len(negative),witness=bad,
              max_ratio=ratio[0],max_ratio_exponents=best,L=int(L[best]),Z=int(Z[best]),secs=round(time.monotonic()-start,2))),flush=True)
if __name__=='__main__':
    for n in map(int,__import__('sys').argv[1:]):audit(n)
