"""Independent numerical audit of the two Matveev reductions; no floating-point arithmetic."""
from fractions import Fraction
from math import isqrt

rows = [
    (15084172160000000000000000000, -13362421320000000000,
     24000000000, 8729266287567030, 4867036),
    (17217508400000000000000000000, -7495757568000000000,
     60000000000, 1594213739146527, 2032020),
]
for A,B,v,D,period in rows:
    h,C = 333333333,-1388417507
    H,delta = h*A,B*B-4*A*C
    assert H == v*v*D and 0 < delta < 10**40
    # Complete quotient (sqrt(D)+m)/q. The return to 2*a0 completes one period.
    a0=isqrt(D)
    assert a0*a0 < D < (a0+1)**2
    m,q,a=0,1,a0
    for i in range(1,period+1):
        m=q*a-m
        q,rem=divmod(D-m*m,q)
        assert q>0 and rem==0
        a=(a0+m)//q
        assert (a==2*a0) == (i==period)
    assert period%2==0 and 2*a0+1<2*10**8
    # The norm-one Pell convergent has at most 'period' partial quotients.
    # Its log-unit is at most (period+1)*log(2*10^8)<20*(period+1).
    assert 20*(period+1) < 10**8
# Bound t^4.5 by t^5 and 1+log 2 by 2 for the prefactor.
prefactor=Fraction(14,10)*30**6*3**5*4*2
assert prefactor < 2*10**12
# With A1=A2=3*10^8, A3=5, the full coefficient is less than 10^30.
assert prefactor*(3*10**8)**2*5 < 10**30
# At e=10^33, 1+log(100+100e)<85 (using log(10)<2.31).
assert 1+36*Fraction(231,100)<85
assert 41*3+85*10**30 < 9*2*10**33
print("PASS: both even Pell periods, norm parameters, Matveev coefficient <10^30, e<10^33.")
