"""Exact prime union for the corner-star of a balanced multiplicative box."""
from fractions import Fraction
from itertools import product
from math import prod
from sympy import factorint, isprime
import json
for bases, sizes in [((2,3),(4,8,12,16,20,24)),((Fraction(2,3),Fraction(5,2)),(4,8,12,16,20)),((2,3,5),(3,5,7,9))]:
    for m in sizes:
        S=set(); height=0
        for v in product(range(m),repeat=len(bases)):
            if not any(v):continue
            x=prod(Fraction(q)**e for q,e in zip(bases,v))
            a=x.numerator+x.denominator
            fac=factorint(a)
            assert all(isprime(p) for p in fac) and prod(p**e for p,e in fac.items())==a
            S.update(fac);height=max(height,a)
        print(json.dumps(dict(bases=list(map(str,bases)),side=m,n=m**len(bases),cornerSupport=len(S),maxCornerHeight=height)),flush=True)
