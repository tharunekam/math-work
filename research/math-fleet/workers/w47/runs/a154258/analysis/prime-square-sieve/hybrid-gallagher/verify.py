#!/usr/bin/env python3
"""Exact rational DHR enclosure, hybrid upper prime density. No float inputs.
Uses published bounds 5.35<alpha2<5.36, 4.26<beta2<4.27.
Analytic Gallagher and DHR hypotheses are checked in the accompanying proof,
not by this numerical verifier. Recurrence adapted from W47 72fed24d.
"""
from fractions import Fraction as Q
import json
import sys
K=int(sys.argv[1]) if len(sys.argv)>1 else 4000
assert K%100==0
S=10**16
def lo(x): return Q((x*S).__floor__(),S)
def hi(x): return Q((x*S).__ceil__(),S)
def ln_bounds(x):
    x=Q(x); k=0
    while x>2:x/=2;k+=1
    def series(y):
        w=(y-1)/(y+1);a=2*sum((w**(2*j+1)/Q(2*j+1) for j in range(40)),Q(0))
        return a,a+2*w**81/(81*(1-w*w))
    a,b=series(x);c,d=series(Q(2));return a+k*c,b+k*d
def exp_bounds(x):
    term=val=Q(1)
    for n in range(1,33):term*=x/n;val+=term
    tail=term*x/33
    return val,val+tail/(1-x/34)
n0=10000
Hlo=sum((lo(Q(1,n)) for n in range(1,n0+1)),Q(0));Hhi=sum((hi(Q(1,n)) for n in range(1,n0+1)),Q(0))
a,b=ln_bounds(n0)
Clo=lo(8*exp_bounds(2*(Hlo-b-Q(1,2*n0)))[0]);Chi=hi(8*exp_bounds(2*(Hhi-a))[1])
assert Q(2537,100)<Clo<Chi<Q(2539,100)
a0=Q(535,100);a1=Q(536,100);b0=Q(426,100);b1=Q(427,100)
N=11*K
HL=[Q(0)]*(N+1);HU=HL.copy();FL=HL.copy();FU=HL.copy();fL=HL.copy();fU=HL.copy()
rl=rh=Q(1)
for i in range(1,N+1):
    a=Q(i-1,K);b=Q(i,K);diff=b*b-a*a
    if b<=a0:
        if b>2:
            delta=1/(a*a)-1/(b*b)
            rl=lo(rl-delta*HU[i-2*K]);rh=hi(rh-delta*HL[i-1-2*K])
        HL[i]=lo(rl*b*b);HU[i]=hi(rh*b*b)
        assert HL[i]>0
        FL[i]=lo(Clo/HU[i]);FU[i]=hi(Chi/HL[i])
    elif b<=a1:
        FL[i]=lo(FL[i-1]*(a/b)**2);FU[i]=FU[i-1]
    else:
        FL[i]=lo((a*a*FL[i-1]+diff*fL[i-1-K])/(b*b))
        FU[i]=hi((a*a*FU[i-1]+diff*fU[i-K])/(b*b))
    FL[i]=max(Q(1),FL[i]);FU[i]=min(FU[i],FU[i-1]) if i>1 else FU[i]
    if b>b0:
        if b>b1:fL[i]=lo((a*a*fL[i-1]+diff*FL[i-K])/(b*b))
        fU[i]=hi((a*a*fU[i-1]+diff*FU[i-1-K])/(b*b))
    fL[i]=max(fL[i],fL[i-1]);fU[i]=min(Q(1),fU[i]);assert FL[i]<=FU[i] and fL[i]<=fU[i]

def certify(U,V,r,eta):
    start=V*(1-1/U);end=V-1
    first=int(start*K);last=int(end*K);assert end*K==last and first>0
    I=Q(0)
    for j in range(first,last):
        a=max(start,Q(j,K));b=Q(j+1,K)
        assert b>a
        I+=hi(FU[j]*(b-a)*(1-U+U*b/V)/(V-b))
    f=fL[int(V*K)]
    # Reserve 1/100 of additive error in the prime-density integral.
    # This is obtained by taking the fixed displacement exponent sufficiently small.
    mu=Q(4001,1000)
    threshold=hi(mu*U-1+(I+eta)/f)
    assert threshold<r, (U,V,threshold,float(threshold))
    return {'U':str(U),'V':str(V),'r':r,'f_lower_scaled':str(f*S),'integral_upper_scaled':str(I*S),'additive_integral_error':str(eta),'mu':str(mu),'threshold_upper_scaled':str(threshold*S),'sieving_exponent':str(1/(2*V))}
rows=[certify(Q(53,50),Q(11),5,Q(1,100)),certify(Q(107,100),Q(39,4),5,Q(1,200)),certify(Q(121,100),Q(59,10),6,Q(1,100))]
print(json.dumps({'scale':str(S),'mesh':K,'C_lower_scaled':str(Clo*S),'C_upper_scaled':str(Chi*S),'grid_checks':N,'certificates':rows,'exit':0},indent=2))
