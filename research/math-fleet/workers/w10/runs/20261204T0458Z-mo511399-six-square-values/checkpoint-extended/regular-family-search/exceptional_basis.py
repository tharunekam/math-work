"""Augment known Dujella points by independent squareclasses on the split cubic."""
import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from math import isqrt
from sympy import factorint
p=argparse.ArgumentParser();p.add_argument('points');p.add_argument('known');p.add_argument('radius',type=int);args=p.parse_args()

@lru_cache(maxsize=None)
def squareclass(n):
    return frozenset(h for h,v in factorint(abs(n)).items() if v%2) ^ ({-1} if n<0 else frozenset())

def signature(x,a,b,c):
    d=a*b*c
    e=(-a*b,-a*c,-b*c)
    X=x*d
    result=set()
    for i in [0,1]:
        t=X-e[i]
        if t==0:
            t=Fraction((e[i]-e[(i+1)%3])*(e[i]-e[(i+2)%3]))
        result.update((i,h) for h in squareclass(t.numerator)^squareclass(t.denominator))
    return frozenset(result)

def insert(v,basis):
    while v:
        p=max(v)
        if p not in basis:
            basis[p]=v
            return True
        v=v^basis[p]
    return False

known={}
for line in open(args.known):
    a,_,_,_,n,*xs=map(int,line.split())
    if n>=4:known[a]=xs
points=defaultdict(set)
for line in open(args.points):
    a,b,c,u,v,sq=map(int,line.split())
    assert sq*sq==v*(a*u+v)*(b*u+v)*(c*u+v)
    points[a].add(Fraction(u,v))
for a,xs in known.items():
    b=3*a+1;c=24*a*a+12*a+1
    basis={}; initial=list(dict.fromkeys([0,2]+sorted(set(xs)-{2,8,288*a*a+192*a+26})))
    for x in [Fraction(-1,i) for i in (a,b,c)]+list(map(Fraction,initial)):
        insert(signature(x,a,b,c),basis)
    gens=initial[:]
    for x in sorted(points[a],key=lambda t:(max(abs(t.numerator),t.denominator),t)):
        if x in gens:continue
        if insert(signature(x,a,b,c),basis):
            gens.append(x)
    print('dujellaPlus',a,a,b,c,args.radius,len(xs),*xs,len(gens),*gens)
