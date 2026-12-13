import json
from fractions import Fraction as F
from itertools import product

counts=dict(pair_spectral_ledgers=0,over_half_rank_ledgers=0,hinge_checks=0,scalar_profiles=0,strict_scalar_profiles=0,threshold_checks=0)
# Exact rational canonical blocks. s=0 and s=1 account for perpendicular and shared ranges.
for m in range(1,6):
    for ss in product([F(0),F(3,5),F(4,5),F(1)],repeat=m):
        common=ss.count(1)
        for extra in (0,1,3):
            N=2*m-common+extra
            eig=[F(0)]*extra
            for s in ss:
                eig.extend([F(2)] if s==1 else [1-s,1+s])
            assert len(eig)==N and sum(eig)==2*m
            hinge=sum(max(0,1-F(3,2)*v) for v in eig)
            rhs=N-2*m+sum(max(0,F(3,2)*s-F(1,2)) for s in ss)
            assert hinge==rhs and rhs<=N-2*m+F(9,8)*sum(s*s for s in ss)
            counts['pair_spectral_ledgers']+=1
            counts['over_half_rank_ledgers']+=int(2*m>N)
for i in range(-1000,1001):
    s=F(i,100)
    assert max(0,3*s/2-F(1,2))<=F(9,8)*s*s
    counts['hinge_checks']+=1
for i in range(101):
    gamma=1+F(i,100)
    L=(2*gamma**2-19*gamma+23)/(6*(8-3*gamma))
    for j in range(51):
        x=F(j,100);C=F(3,2)-gamma-2*x;a=2*gamma-F(3,2)+3*x;c=F(9,8)*gamma;h=gamma-F(1,2)+x
        k=a/(2*c);assert k>=x
        target=C+a*x-c*x*x
        assert target>=L and h*k-(a*k-c*k*k)==k*(F(1,4)-x/2)
        for l in range(41):
            p=x+(1-x)*F(l,40)
            e=max(C+a*p-c*p*p,C+h*p)
            assert e>=target
            counts['scalar_profiles']+=1;counts['strict_scalar_profiles']+=int(e>target)
        counts['threshold_checks']+=1
assert F(2-19+23,6*5)==F(1,5)
assert (2*F(7,5)**2-19*F(7,5)+23)/(6*(8-3*F(7,5)))==F(4,285)
print(json.dumps(counts,sort_keys=True,indent=2))
