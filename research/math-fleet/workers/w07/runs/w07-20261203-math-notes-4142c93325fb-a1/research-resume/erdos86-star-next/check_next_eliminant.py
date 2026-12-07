"""Exact optional independently reviewed extension excluding d=3, j=1."""
from fractions import Fraction
from math import isqrt

d,j=3,1
alpha=j*(d+3)-3
beta=d+j
x=Fraction(-beta**2,alpha)
v=(x+1)*((x+2)*d+3*x+j)-d
h=alpha**5*((x+1)*v*v-x+1)
assert h==-11681613
assert abs(h)==9*97*13381
assert all(all(p%i for i in range(2,isqrt(p)+1)) for p in (97,13381))
assert 3**15>2*Fraction(25,3)**5
candidates=[]
for divisor in (1,97,13381,97*13381):
    if divisor<25 or (divisor-16)%3:
        continue
    k=(divisor-16)//3
    w=(k+2)*d+3*k+j
    u=w+1
    prod=(k+1)*w-d
    square=3*k*k+11*k+12
    assert u*u-4*prod==4*square
    floor=isqrt(square)
    assert floor*floor<square<(floor+1)**2
    candidates.append((divisor,k,square,floor))
assert len(candidates)==3
print(candidates)
