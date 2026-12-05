#!/usr/bin/env python3
"""Exact strengthened nested-star certificate. No assumed primality of factors."""
from fractions import Fraction as F
from math import isqrt, prod
from audit import fib, power_ge

def lucas(n): return fib(n-1)+fib(n+1)
def isprime(n): return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
# By the odd-half identity Q^(6D)-I=L_(3D) Q^(3D), every p in group D
# divides L_(3D). It is enough to bound the number of all odd prime factors.
# The explicit odd parts below are fully factored by exact trial division.
fac={7:[29,211],11:[199,9901],13:[79,521,859],17:[919,3469,3571],19:[229,9349,95419],23:[139,461,691,1485571]}
for q,ps in fac.items():
    assert lucas(3*q)==4*prod(ps)
    assert all(isprime(p) for p in ps)
    assert len(ps)==len(set(ps))
    assert F(len(ps),q)<=F(1,3)
    print(f'q={q} exact first-level prime count <= {len(ps)}')
ps=[65269,620929,8844991,599786069]
assert all(isprime(p) for p in ps) and len(set(ps))==4
assert lucas(147)==lucas(21)*prod(ps)
# Primes in exact D=49 do not divide L_21; at most these four factors.
print('q=7 level 2 exact count <= 4')
assert power_ge(F(28*29,9),F(2,3),F(13,8),6)
# Thus q>=29 has k_q/q<1/3 by (3).
for q0,start,prior,vals in [
    (7,3,F(2,7)+F(4,49),[166,119,92,75,63,54,48]),
    (11,2,F(2,11),[211,130,93,72,59,50,43,38]),
    (13,2,F(1,3),[194,120,86,67,55,46,40,35]),
]:
    assert start+len(vals)-1==9
    for a,v in enumerate(vals,start):
        D=q0**a; alpha=F(v,1000); base=F(D-1)*alpha*D/3
        assert base>1 and power_ge(base,2*alpha,F(13,8),6)
    total=prior+sum(F(v,1000) for v in vals)
    assert total<1
    print(f'q lower bound {q0}, nine-level budget {total} ({float(total):.9f} for display only)')
