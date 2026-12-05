#!/usr/bin/env python3
"""Exact sufficient LLL thresholds for overlapping squarefree supports of size 2/3."""
from fractions import Fraction as F
from functools import lru_cache
DEN=1000
R=13**(6*DEN); L=8**(6*DEN)
@lru_cache(None)
def B(D):
    def ok(a):
        x=a*D*(D-1)
        return x>=3*DEN and x**(2*a)*L>=R*(3*DEN)**(2*a)
    lo,hi=1,DEN
    assert ok(hi)
    while lo<hi:
        mid=(lo+hi)//2
        if ok(mid):hi=mid
        else:lo=mid+1
    assert ok(lo) and (lo==1 or not ok(lo-1))
    return F(lo,DEN)
def criterion(Q,Delta):
    u,v,w=(B(Q**k) for k in (1,2,3)); x=F(1,3*Delta-2)
    return (u<1 and v<(1-u)**2*x*(1-x)**(2*(Delta-1)) and w<(1-u)**3*x*(1-x)**(3*(Delta-1))), (u,v,w)
for Delta in [2,3,4,5,6,8,10]:
    m=3
    while not criterion(2**m,Delta)[0]:m+=1
    assert m==3 or not criterion(2**(m-1),Delta)[0]
    ok,(u,v,w)=criterion(2**m,Delta)
    assert ok
    print('max incidence',Delta,'all spokes >= 2^'+str(m),'u,v2,v3',u,v,w)
print('exact LLL sufficient thresholds: PASS')
