import json
from fractions import Fraction as F
from math import isqrt
from itertools import product

counts=dict(general_lattice_checks=0,near_cases=0,far_cases=0,
            finite_degree_checks=0,finite_near_cases=0,finite_far_cases=0,
            wide_square_profiles=0,wide_count_profiles=0,narrow_count_profiles=0)
for i,j,k in product(range(51),range(51),range(-4,5)):
    r=F(i,100); a=F(j,100); f=4*(k-r)**2
    if r<=a:
        if k==0: assert f<=4*a*a
        else: assert f>=4*(1-a)**2
        counts['near_cases']+=1
    else:
        assert f>4*a*a
        counts['far_cases']+=1
    counts['general_lattice_checks']+=1
# Finite d: compare sqrt(d) with rational breakpoints by squaring, never numerically.
for d in range(4,10001):
    m=isqrt(d); k0=m if 4*d<(2*m+1)**2 else m+1
    nearest_low=(k0==m)
    for a in (F(1,8),F(19,100)):
        near=(d<=(m+a)**2 if nearest_low else d>=(m+1-a)**2)
        if near:
            f0=F((d-k0*k0)**2,d)
            assert f0<=a*a*(2+a/m)**2
            for k in (k0-1,k0+1):
                f=F((d-k*k)**2,d)
                assert f>=(1-a)**2*(2-(1+a)/m)**2
                counts['finite_degree_checks']+=1
            counts['finite_near_cases']+=1
        else:
            for k in (m,m+1):
                f=F((d-k*k)**2,d)
                assert f>=a*a*(2-F(1,m))**2
                counts['finite_degree_checks']+=1
            counts['finite_far_cases']+=1
base=F(2591,12500); wide=F(21,100); D=wide-base; m0=F(41209,390625)
e=D/m0; c=F(2,5)+F(1,1350)
assert e==F(2125,82418)
assert F(9,5)*(F(361,1000)-c)**2>D
assert F(9,5)*(F(11,25)-c)**2>D
for i in range(5001):
    x=F(i,10000)
    if F(9,5)*(x-c)**2<=D:
        assert F(361,1000)<=x<=F(11,25)
        counts['wide_square_profiles']+=1
for i,j in product(range(101),range(101)):
    t=F(41,100)+(F(3567,6250)-F(41,100))*F(i,100); h=e*F(j,100)
    assert 1-t-h/F(361,2500)>F(1,4)
    assert t-h/F(17,20)-wide/F(4061,2500)>F(1,4)
    counts['wide_count_profiles']+=1
    t=F(9,20)+(F(6659,12500)-F(9,20))*F(i,100)
    z=F(9,250)*(2*F(j,100)-1); e0=F(1125,164836)
    assert 1-t-16*e0>=F(341,1000)
    assert t-F(8,7)*e0-F(416,4125)>=F(341,1000)
    assert (1-t-abs(z))/2-16*e0>=F(98,1000)
    assert (t-abs(z))/2-F(8,7)*e0-F(416,4125)>=F(98,1000)
    counts['narrow_count_profiles']+=1
print(json.dumps(counts,sort_keys=True,indent=2))
