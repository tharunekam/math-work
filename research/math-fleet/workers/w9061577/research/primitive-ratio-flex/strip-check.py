#!/usr/bin/env python3
from fractions import Fraction as Q
from math import factorial

# Machin's formula and alternating series bound pi from below.
pi_lo=16*sum((-1)**k*Q(1,(2*k+1)*5**(2*k+1)) for k in range(4))-Q(4,239)
assert pi_lo>Q(6283,2000)
s=Q(26,15)*Q(6283,2000)
exp_lo=sum(s**k/factorial(k) for k in range(17))
assert exp_lo>Q(6250,27)
x=Q(27,6250)
e4_lo=1-240*x+2160*x*x-12960*x**3/(1-3*x)
assert e4_lo>Q(1,1000)
assert 24*x/(1-x)<Q(1,4) and 2*x<1
assert (26*163)**2<3*(15*164)**2
assert 676*163<225*(3*163+1)
assert Q(442368,700*1200**4)<Q(1,10**9)
for a in range(1,164):
    for b in range(1,164//a+1):
        if 163*a<164*b and 163*b<164*a:
            assert a==b
        assert not (3*a<b and 225*b<676*a)
print("Exact strip, q-series, family bound, and all candidate isogeny degrees passed.")
