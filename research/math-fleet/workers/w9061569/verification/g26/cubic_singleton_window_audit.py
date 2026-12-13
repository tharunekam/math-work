"""Exact scalar checks for the growing-square-window obstruction; no graph realization claimed."""
from math import isqrt
import json
from sympy import symbols, expand, Rational
h,C,V,X,l=symbols('h C V X l')
W=V+4*l; Y=X+2*l*h
R=2*W*h**2+4*(h+C)*X+(-2*C**3+2*C*W)*h-C**4/2+C**2*W+W**2/2
R2=2*V*h**2+4*(h+C)*Y+(-2*C**3+2*C*V)*h-C**4/2+C**2*V+V**2/2+(4*C**2+2*V)*l+4*l**2
assert expand(R-2*l*W+4*l**2-R2)==0
for v in [-4,-2]:
    f=4*l**2+(2+4*v)*l+Rational(v*v,2)-(2*l**2-25)
    # Complete the square; use rational symbolic coefficients.
    assert expand(f-(2*(l+Rational(2+4*v,4))**2+Rational(v*v,2)+25-Rational((2+4*v)**2,8)))==0
count=odd=even=0
for h in range(1,20001):
    for l in range(-isqrt(h//16),isqrt(h//16)+1):
        assert 16*l*l<=h
        # Y=(5/2)h-l/2+5/8-l²/h. The distance to any integer is >=1/16.
        num=(20*h-4*l+5)*h-8*l*l
        den=8*h
        rem=num%den
        assert 16*min(rem,den-rem)>=den
        count+=1
        for V in (-4,-2):
            # Y=(-1/2-V)h-l²/h. Odd h is separated from integers;
            # even h has a unique possible integer within radius 1/4.
            num=(-1-2*V)*h*h-2*l*l; den=2*h
            if h%2:
                rem=num%den
                assert 16*min(rem,den-rem)>=7*den
                odd+=1
            else:
                y0=(-1-2*V)*h//2
                assert 0<=y0*den-num<=den//16
                assert (y0-1)*den < num-den//4 < y0*den
                assert y0*den<=num+den//4<(y0+1)*den
                assert 4*l*l+(2+4*V)*l+V*V//2>=2*l*l-25
                even+=1
print(json.dumps(dict(symbolic_identities=3,trace_rounding_controls=count,odd_rounding_controls=odd,even_rounding_and_growth_controls=even,maximum_h=20000,maximum_absolute_shift=isqrt(20000//16),passed=True),indent=2))
