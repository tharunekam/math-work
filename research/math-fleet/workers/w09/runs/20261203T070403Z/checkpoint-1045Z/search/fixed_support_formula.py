#!/usr/bin/env python3
"""Symbolic-in-n translated coefficients for fixed finite exponent support.

LHS uses multinomial falling-factorial moments; RHS uses exact Bernoulli/binomial
moments. These formulas apply when n >= len(beta)+1 and K=2*n-2.
"""
from itertools import product
from math import factorial
import sympy as s
from sympy.functions.combinatorial.numbers import stirling

n=s.symbols('n',integer=True,positive=True)
v=s.symbols('v')


def falling(x,k):return s.prod(x-j for j in range(k))
def binomial_poly(x,k):return falling(x,k)/factorial(k)


def occupation(n,b,r):
    return s.expand(sum((-1)**(r-j)*s.binomial(r,j)*binomial_poly(n*j,b)
                        for j in range(r+1)))


def translated_parts(beta):
    ell=len(beta);degree=sum(beta);k=2*n-2
    left=0
    for rs in product(*(range(b+1) for b in beta)):
        r=sum(rs)
        term=falling(k,r)/n**r
        for b,t in zip(beta,rs):term*=occupation(n,b,t)/factorial(t)
        left+=term
    moments=[sum(stirling(j,t,kind=2)*falling(n-ell,t)/2**t for t in range(j+1))
             for j in range(degree+1)]
    right=0
    for bits in product((0,1),repeat=ell):
        size=sum(bits)
        poly=s.Poly(s.prod(binomial_poly(k+2*n*bit-2*(size+v),b)
                            for bit,b in zip(bits,beta)),v)
        right+=sum(c*moments[p[0]] for p,c in poly.terms())/2**ell
    return s.factor(left),s.factor(right)


if __name__=='__main__':
    import json
    from pathlib import Path
    rows=[]
    for beta in [(1,1),(2,),(2,2,1),(3,1,1),(3,2),(4,1),(5,)]:
        left,right=translated_parts(beta)
        row={'beta':beta,'valid_for_n_at_least':len(beta)+1,
             'left':str(left),'right':str(right),'difference':str(s.factor(left-right))}
        rows.append(row);print(json.dumps(row),flush=True)
    bl,br=translated_parts((2,2,1));al,ar=translated_parts((3,1,1))
    ratio={'ratio_alpha_minus_beta':str(s.factor(ar/al-br/bl))}
    print(json.dumps(ratio),flush=True)
    Path('fixed-support-formulas.json').write_text(json.dumps({'coefficients':rows,'exchange':ratio},indent=2)+'\n')
