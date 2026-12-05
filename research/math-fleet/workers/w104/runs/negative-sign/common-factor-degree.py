"""Compute exact common right-factor degree by a bivariate binary gcd."""
import json
import math
import sys
from functools import lru_cache
import sympy as sp

x, z = sp.symbols('x z')


@lru_cache(None)
def coefficients(n):
    if n < 2:
        return n
    # The two conjugate inputs are roots of T^2+T+z.
    return coefficients(n-1) ^ (coefficients(n-2) << 1)


@lru_cache(None)
def divided(n):
    word = coefficients(n)
    return sp.Poly(sum(x**i+z**i for i in range(1,word.bit_length())
                       if word>>i&1),x,z,modulus=2)


def main():
    limit=int(sys.argv[1]) if len(sys.argv)>1 else 35
    rows=[]
    for b in range(7,limit+1,2):
        for a in range(3,b-2,2):
            if math.gcd(a,b)!=1:
                continue
            f=int(divided(a).gcd(divided(b)).degree(x))
            h=(b-a)//2
            H=h//f
            L=a*((b-1)//2)//f
            count=2*min(L-2,L-H+1)
            assert (a-1)%(2*f)==(b-1)%(2*f)==0 and H>=2
            assert count>=2*b
            rows.append(dict(a=a,b=b,f=f,L=L,H=H,lower=count))
    print(json.dumps(rows,indent=2))


if __name__=='__main__':
    main()
