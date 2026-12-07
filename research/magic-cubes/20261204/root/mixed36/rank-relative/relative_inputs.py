"""Check the squareclass inputs and ramified-prime valuations in RELATIVE_DESCENT.md."""
from fractions import Fraction as F
from math import prod
import json

D,E=721,35929
N=D*E*(E-D)
primes=(2,3,7,19,31,61,103,163)
assert N==2**3*3**3*prod(primes[2:])


def valuation(r,p):
    a,b=r.numerator,r.denominator
    w=0
    while a%p==0:
        a//=p;w+=1
    while b%p==0:
        b//=p;w-=1
    return w,F(a,b)


records=[]
for m in (5208,342,N//27):
    a=F(m**3,4*N)
    c=F(12*N,m**3)
    assert c*a==3
    order={}
    for p in primes:
        v,u=valuation(a,p)
        order[p]=v
        if p!=3:
            assert v%3!=0
    v3,u=valuation(a,3)
    residue=u.numerator*pow(u.denominator,-1,9)%9
    assert v3%9 or residue==7
    records.append({'M0':m,'C':str(c),'a':str(a),'valuations':order,'unit_mod_9':residue})
print(json.dumps(records,indent=2))
