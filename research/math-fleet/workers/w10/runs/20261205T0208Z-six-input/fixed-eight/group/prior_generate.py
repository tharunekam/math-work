"""Produce curves, known witnesses and squarefree kernels for the bounded sieve."""
import argparse
import sys
from math import isqrt
from sympy import factorint


def curve(family, k):
    if family == "double":
        b = 4*k + 4
        return b, (b-1)**2, [k, 4*k+1]
    if family == "sadowski4":
        b = k*k + 2
        c = (k*k+1)*(k**3-k*k+2*k-1)*(k**3+k*k+2*k+1)
        return b, c, [k*k+1,k*(k-1)*(k*k-k+2),k*(k+1)*(k*k+k+2),k**6+2*k**4+k*k-2]
    if family == "andrasek4":
        return (k**4-3*k*k+1, k**6-7*k**4+13*k*k-3,
                [k*k-5,k*k-1,k**4-2*k**3-3*k*k+6*k-1,k**4+2*k**3-3*k*k-6*k-1])
    if family == "pell4":
        # (n,m)=(3,1),(7,3),(18,8),... solves n^2-5m^2=4.
        n,m=3,1
        for _ in range(k):
            n,m=(3*n+5*m)//2,(n+3*m)//2
        if m%2==0:
            return None
        c=(25*m**4+20*m*m-1)//4
        return 2,c,[4,(m*m-1)//2,(n*n-1)//2,(25*m**4+20*m*m-13)//8]
    raise ValueError(family)


def main():
    p=argparse.ArgumentParser()
    p.add_argument("family",choices=["double","sadowski4","andrasek4","pell4"])
    p.add_argument("first",type=int); p.add_argument("last",type=int); p.add_argument("ceiling",type=int)
    args=p.parse_args()
    for k in range(args.first,args.last+1):
        value=curve(args.family,k)
        if not value:
            continue
        b,c,xs=value
        if min(b,c)<=1 or b==c:
            continue
        xs=sorted(set(x for x in xs if x>0))
        assert all(isqrt(v:=(x+1)*(b*x+1)*(c*x+1))**2==v for x in xs)
        # gcd(x+1,bx+1) divides b-1. Every prime of odd valuation in x+1
        # therefore divides (b-1)(c-1). Enumerate the squarefree products.
        primes=sorted(set(factorint(b-1))|set(factorint(c-1)))
        ds=[1]
        for prime in primes:
            ds += [d*prime for d in ds if d*prime<=args.ceiling+1]
        print(args.family,k,b,c,args.ceiling,len(xs),*xs,len(ds),*ds,flush=True)


if __name__=="__main__":
    main()
