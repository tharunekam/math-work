from fractions import Fraction as F
from itertools import product
# Exact exponent-vector sums, checked against the symbolic max-shell bounds.
for r in range(2,6):
    for E in range(1,8):
        z=sum((F(1,sum(j)) for j in product(range(1,E+1),repeat=r)),F(0))
        assert z<=r*E**(r-1)
        if r==2:
            assert z<=F(3*E,2)-sum((F(1,t) for t in range(1,E+1)),F(0))
print('28 general max-shell checks pass')
H=F(0);S=F(0)
for t in range(1,101):
    H+=F(1,t)
    S+=2*sum((F(1,t+i) for i in range(1,t+1)),F(0))-F(1,2*t)
    assert S<=F(3*t,2)-H
    assert 7*S/F(126*t)<=F(1,12)
    if t<=5: print('edge exponent',t,'exact sum',S,'cycle k',-(-84*S.numerator//S.denominator))
assert sum(F(1,i+j) for i in (1,2) for j in (1,2))==F(17,12)
print('100 edge-shell bounds pass')
