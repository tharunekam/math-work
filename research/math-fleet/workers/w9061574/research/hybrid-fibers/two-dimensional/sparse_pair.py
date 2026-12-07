#!/usr/bin/env python3
"""Reproduce the complementary-prime lift from the committed eight-diagonal CRT."""
from math import gcd, prod, isqrt
from pathlib import Path
import json
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

here = Path(__file__).resolve().parent
old = json.loads((here.parent / "combined-plus-four.json").read_text())
M, X, m = (int(old[k]) for k in ("modulus", "root", "residue"))
T = 15540
factors = {5:2, 7:2, 11:1, 13:1, 29:1, 31:1, 43:1, 61:1, 71:1,
           149:1, 211:1, 223:1, 421:1, 2221:1, 2591:1, 3109:1,
           4441:1, 6217:1, 15541:1, 31081:1}
def prime(p):
    return all(p % n for n in range(2, isqrt(p)+1))
assert all(prime(p) for p in (*factors,1481,1777))
assert prod(p**e for p,e in factors.items()) == gcd(2**T-1,3**T-1)
assert 0 <= X < M and pow(X,7,M) == m
assert gcd(m*2*3**7+1,M) == 1
fresh = [(1481,308,601,1480,3,1268,1),
         (1777,1282,882,888,25,588,829)]
def check(r):
    p, x, s, e, g, a, b = r
    assert M % p and pow(x,7,p) == s and pow(g,e,p) == 1
    assert pow(g,a,p) == 2 and pow(g,b,p) == 3
    assert all(pow(g,e//q,p) != 1 for q in range(2,e+1) if e%q == 0 and prime(q))
    assert (37*a + 444*b) % e == 0 and (2220*b) % e == e//2
    assert (s*2*pow(3,7,p)) % p == (p-1 if p == 1481 else 1)
    assert T*a % e == 0 and T*b % e == e//2
for r in fresh:
    check(r)
Y, A = X, M
for p,x,*_ in fresh:
    Y += A*((x-Y)*pow(A,-1,p)%p)
    A *= p
assert 0 <= Y < A and Y%M == X and all(Y%p == x for p,x,*_ in fresh)
assert Y**7 > max(1481,1777)
locked = [p for p in factors if M%p == 0]
assert locked == [5,7,11,13,29,31,43,61,71,211,421]
by_ordinary = by_power = both = missed = 0
for u in range(T//37):
    k = 1+37*u
    for j in range(T//2220):
        l = (7+444*u+2220*j)%T
        ordinary = any((m%p*pow(2,k,p)*pow(3,l,p)+1)%p == 0 for p in locked)
        power = k%7 == l%7 == 0
        by_ordinary += ordinary
        by_power += power
        both += ordinary and power
        missed += not ordinary and not power
        for s in (0,1):
            for t in (0,1):
                K,L = k+s*T,l+t*T
                count = sum((v*pow(2,K,p)*pow(3,L,p)+1)%p == 0
                            for p,_,v,*_ in fresh)
                assert count == 1
assert (by_ordinary,by_power,both,missed) == (1756,60,46,1170)
print(json.dumps(dict(base_period=T,index=37*2220,coarse_cells=2940,
                      old_ordinary=by_ordinary,old_power=by_power,both=both,
                      previously_unhit_by_periodic_subpool=missed,
                      base_anchor_old_gcd=1,root_digits=len(str(Y)),
                      progression_modulus_digits=len(str(A))),sort_keys=True))
