"""Find the first integer negative Esscher tilt exposing the ninth-square zero pair."""
from fractions import Fraction as F
from math import comb,gcd,lcm
import json

from review_square_orders import reconstruct


def tangent_count(P,L):
    d=len(P)-1
    # Right-half-plane parameter w maps to normalized MGF argument
    # -L+(1+L)(1-w)/(1+w) = (1-(2L+1)w)/(1+w).
    T=[F(0)]*(d+1)
    for j,c in enumerate(P):
        for i in range(j+1):
            t=c*comb(j,i)*(-(2*L+1))**i
            for h in range(d-j+1):
                T[i+h]+=t*comb(d-j,h)
    denom=lcm(*(t.denominator for t in T))
    coefficients=[int(v*denom) for v in reversed(T)]
    assert coefficients[0]>0
    width=(d+2)//2
    previous=(coefficients[::2]+[0]*width)[:width]
    current=(coefficients[1::2]+[0]*width)[:width]
    signs=[previous[0]>0,current[0]>0]
    for _ in range(d-1):
        nxt=[current[0]*v-previous[0]*w for v,w in zip(previous[1:],current[1:])]+[0]
        assert nxt[0]!=0
        scale=(1 if current[0]>0 else -1)*gcd(*nxt)
        previous,current=current,[a//scale for a in nxt]
        signs.append(current[0]>0)
    return sum(x!=y for x,y in zip(signs,signs[1:])),''.join('+' if x else '-' for x in signs)


P,_,_=reconstruct(9)
a,b=0,1
while tangent_count(P,b)[0]==0:
    a,b=b,2*b
while b-a>1:
    m=(a+b)//2
    if tangent_count(P,m)[0]==0:
        a=m
    else:
        b=m
left=tangent_count(P,a)
right=tangent_count(P,b)
assert left[0]==0 and right[0]==2
print(json.dumps({'rank':9,'last_integer_zero_count_0':a,'first_integer_zero_count_2':b,
                  'last_line_routh_signs':left[1],'first_line_routh_signs':right[1]},indent=1))
