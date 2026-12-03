"""Exact constants for the Schur-monotone expectation obstruction."""
from fractions import Fraction as Q
from math import factorial, prod

blocks=200
limit=Q(303,500)
for j in range(102):
    u_mid=Q(2*j+1,2*blocks)
    x=u_mid/(1-u_mid)
    u_high=Q(j+1,blocks)
    R=(1+4*u_high)/(9*x)
    bound=((1+x)/2)**blocks*max(R**j,R**(j+1))
    assert bound<limit**blocks

v=(3,12,22,9,3,1)
assert sum(v)==50 and sum(j*c for j,c in enumerate(v))==100
L50=(4/Q('7.39'))**50 * Q(1,3)**(2*v[0]+v[1]) * prod(
    Q(50,k*factorial(j))**k for j,k in enumerate(v))
assert L50>Q(609,1000)**50
e2_upper=sum(Q(2**j,factorial(j)) for j in range(13))+Q(2**13,factorial(13))/(1-Q(2,14))
assert e2_upper<Q('7.39')
print('102 rational bounds on intervals covering [0,.51] satisfy rate < .606')
print('The rational lower bound for the multinomial type rate exceeds .609')
