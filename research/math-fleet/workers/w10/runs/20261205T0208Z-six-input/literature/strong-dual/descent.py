"""Finite local obstruction certificates for the extra b and c torsion marks."""
import json
from itertools import combinations
from math import gcd,prod
from sympy import factorint
def cover(A,B):
    primes=list(factorint(abs(B)));out={}
    for n in range(len(primes)+1):
        for p in combinations(primes,n):
            for e in (1,-1):
                d=e*prod(p);bad=None
                for q in [16,32,64,81,49,289,121,13,19,23,29]:
                    sq={i*i%q for i in range(q)}
                    if not any((d*i**4+A*i*i*j*j+B//d*j**4)%q in sq for i in range(q) for j in range(q) if gcd(gcd(i,j),q)==1):
                        bad=q;break
                out[d]=bad
    return out
E=cover(-11,-8);E2=cover(22,153)
assert {d for d,q in E.items() if q is None}=={1,-2}
assert {d for d,q in E2.items() if q is None}=={1,17}
def order(p):
    return 1+sum((y*y-x*(x*x-11*x-8))%p==0 for x in range(p) for y in range(p))
assert order(5)==6 and order(19)==16
print(json.dumps(dict(cover=E,dual=E2,counts={5:order(5),19:order(19)}),separators=(',',':')))
