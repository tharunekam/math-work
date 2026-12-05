"""Expand all Kummer coefficient classes arising from bounded anchor pairs on eleven five-mark curves."""
from itertools import combinations
from math import isqrt,prod
from sympy import factorint
from pell_fibers import records,factors
from two_height_coefficients import H
import json,sys

def sf(x):return prod(int(p)for p,e in factorint(x).items() if e%2)
def small_squareclass(z,primes):
    d=1
    for p in primes:
        e=0
        while z%p==0:z//=p;e+=1
        if e%2:d*=p
    assert isqrt(z)**2==z
    return d
if __name__=='__main__':
    D={}
    for r in json.load(open(sys.argv[1])):
        for u,v in combinations(sorted(int(x)for x in r['marks']if int(x)<=int(sys.argv[2])),2):
            ks={sf((1+a*u)*(1+a*v))for a in r['abc']};D.setdefault((u,v),{1}).update(ks)
    if len(sys.argv)>4:
        allowed=set(map(int,sys.argv[4].split(',')))
        for u,v in combinations(sorted(H),2):D.setdefault((u,v),set()).update(allowed)
    L=10**int(sys.argv[3]);pairs=classes=nc=0
    for (u,v),ds in sorted(D.items()):
        k=v-u;fs=factors(k);coeffs={}
        for d in sorted(ds):
            ps=set(fs)|set(factorint(d))
            for U,V in records(u*v*d,k,fs,2*u*v*L+u+v):
                z,r=divmod(U-u-v,2*u*v)
                if r or not 1<=z<=L:continue
                A=1+u*z;B=1+v*z;q,rem=divmod(A*B,d)
                assert not rem and isqrt(q)**2==q
                e=small_squareclass(A,ps);f=small_squareclass(B,ps)
                coeffs[z]=[e,f]
        # encode two squareclasses by disjoint bit coordinates in a row-local field
        prime_union=sorted({int(p)for t in coeffs.values()for w in t for p in factorint(w)})
        if len(prime_union)>31:raise ValueError('class index width')
        flags={p:i for i,p in enumerate(prime_union)}
        def key(t):
            h=0
            for i,d in enumerate(t):
                for p in prime_union:
                    if d%p==0:h|=1<<(2*flags[p]+i)
            return h
        print(u,v,len(coeffs),*(q for z,t in sorted(coeffs.items()) for q in (z,key(t))),flush=True)
        pairs+=1;classes+=len(ds);nc+=len(coeffs)
    print('pairs',pairs,'classes',classes,'coefficient incidences',nc,file=sys.stderr)
