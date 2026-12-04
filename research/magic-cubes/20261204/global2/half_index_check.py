from fractions import Fraction as F
from math import gcd
import sympy as sp

v=sp.symbols("v")
upper=(2*v**3-1)/(1+v**3)
lower=v*(2-v**3)/(1+v**3)
assert sp.factor(upper**3-lower**3-(v**3-1))==0
# Inverse of [2]P lies on the tangent at (v,-1).
assert sp.factor(upper+1+v**2*(-lower-v))==0
assert sp.factor(1/lower-upper/lower-(2-v**3)/(v*(2-v**3)))==0
for a in range(1,101):
    for b in range(1,a):
        if gcd(a,b)>1:continue
        u=a**3;w=b**3
        assert gcd(b*(2*u-w),a*(2*w-u))==gcd(b*(u+w),a*(2*w-u))==gcd(a+b,3)
        if u>=2*w:continue
        r=F(b*(2*u-w),a*(2*w-u))
        s=F(b*(u+w),a*(2*w-u))
        assert r>1 and s>1 and r.numerator<s.numerator
print("Doubling and tangent identities, shared primitive gcds, and directed height inequality verified.")
