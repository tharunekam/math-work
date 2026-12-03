#!/usr/bin/env python3
"""Exact expansion of proposed H2 after generic increasing-chain substitution."""
import argparse
import json
from math import comb
from pathlib import Path
import sympy as sp


def polynomial(n):
    z = sp.symbols(f'z0:{n}')
    zero = sp.Poly(0, *z, domain=sp.QQ)
    one = sp.Poly(1, *z, domain=sp.QQ)
    a = [sp.Poly(sum(z[:i+1]), *z, domain=sp.QQ) for i in range(n)]
    e = [one] + [zero]*n
    e2 = [one] + [zero]*n
    for i, v in enumerate(a):
        for r in range(i+1, 0, -1):
            e[r] = e[r]+v*e[r-1]
            e2[r] = e2[r]+v*v*e2[r-1]
    rhs = zero
    for s in range(n):
        b = 2*(n-1-s)
        q, r = divmod(b, n)
        term = e2[s]*(e[n]**q)*e[r]*sp.Rational(1,comb(n,r))
        rhs += term*(2 if s==0 else 1)
    return (sum(a, zero)*sp.Rational(1,n))**(2*n-2) - rhs*sp.Rational(1,2**n)


def check(n):
    diff = polynomial(n)
    negative = [(m,c) for m,c in diff.terms() if c < 0]
    result = {'n':n,'nonzero_coefficients':len(diff.terms()),
              'negative_coefficients':len(negative)}
    if negative:
        m,c = negative[0]
        result['first_negative_exponents']=list(m)
        result['first_negative_coefficient']=str(c)
    return result


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('dimensions',type=int,nargs='+')
    parser.add_argument('--output',required=True)
    args=parser.parse_args()
    results=[]
    for n in args.dimensions:
        result=check(n)
        results.append(result)
        Path(args.output).write_text(json.dumps(results,indent=2)+'\n')
        print(json.dumps(result),flush=True)
