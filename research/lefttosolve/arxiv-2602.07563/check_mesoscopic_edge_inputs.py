"""Exact rational audits of local formulas used by the positive edge-tube comparisons."""
from fractions import Fraction as Q
from itertools import accumulate
from math import prod
from sympy.polys.domains import QQ, QQ_I


def potential(a, survival):
    n=len(survival)
    P=[Q(1),*accumulate(survival,lambda x,y:x*y)]
    direct=sum((P[j-1]-P[j])/(a+j) for j in range(1,n+1))
    weights=[Q(1,(a+j)*(a+j+1)) for j in range(1,n)]+[Q(1,a+n)]
    assert direct==Q(1,a+1)-sum(w*p for w,p in zip(weights,P[1:]))
    if a:
        normal=1-a*direct
        mass=[Q(1,a+1),*[a*w for w in weights]]
        assert sum(mass)==1 and sum(w*p for w,p in zip(mass,P))==normal
        for i in range(1,n+1):
            tail=sum(w*p for w,p in zip(mass[i:],P[i:]))/normal
            assert 0<=(a+i)*tail/a<=1
    else:
        for i in range(1,n+1):
            assert 0<=i*sum(w*p for w,p in zip(weights[i-1:],P[i:]))<=1


def compare_rates(k,t,s):
    real,imag=t.x,t.y
    r=(real**2+imag**2)/real
    old=QQ_I(k*s)/((k-s)*t)-QQ_I(1)/(k-s)
    new=QQ_I(s)/t
    assert old-new==QQ_I(s*s)/((k-s)*t)-QQ_I(1)/(k-s)
    assert old.x>=(1-r/k)*s/r


if __name__=="__main__":
    potentials=0
    for a in range(8):
        for n in range(1,15):
            for j in range(1,6):
                potential(a,[Q(i+j,2*i+j+1) for i in range(1,n+1)])
                potentials+=1
    rates=0
    for k in range(12,37):
        for s in range(1,k):
            for t in [QQ_I(2),QQ_I(2,QQ(1,2)),QQ_I(3,1)]:
                compare_rates(k,t,s)
                rates+=1
    mixtures=0
    for n in range(1,19):
        for v in [Q(1,5),Q(2,7),Q(3,2)]:
            factors=[Q(1,j) for j in range(1,n+1)]
            partial=sum(prod(w/(w-u) for w in factors if w!=u)*u/(u+v) for u in factors)
            assert partial==prod(1/(1+j*v) for j in range(1,n+1))
            mixtures+=1
    print(f"{potentials} exact finite survival telescopes and all coordinate derivative bounds")
    print(f"{rates} exact finite versus infinite complex holding-rate comparisons")
    print(f"{mixtures} exact truncation Laplace products against independent partial fractions")
