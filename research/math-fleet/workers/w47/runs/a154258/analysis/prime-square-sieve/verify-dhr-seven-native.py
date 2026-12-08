#!/usr/bin/env python3
"""Independent rational Darboux enclosure of DHR dimension-two threshold.
Published alpha/beta brackets and monotonicity are analytical inputs.
Use a finer mesh than the original JS checker and integrate the rescaled
Richert integral in its t-coordinate with an exact partial first cell.
"""
from fractions import Fraction as Q
import json
K = 200
S = 10**16

def lo(x):
    return Q((x*S).__floor__(), S)
def hi(x):
    return Q((x*S).__ceil__(), S)

# Independently enclose gamma by H_n-log(n), with a harmonic error bound.
# log computed with atanh series and a rational tail; exp with positive
# Taylor series and a geometric tail. No float arithmetic in certificate.
def ln_bounds(x):
    x=Q(x); k=0
    while x>2: x/=2; k+=1
    def series(y):
        w=(y-1)/(y+1)
        a=2*sum((w**(2*j+1)/Q(2*j+1) for j in range(40)), Q(0))
        return a,a+2*w**81/(81*(1-w*w))
    a,b=series(x); c,d=series(Q(2)); return a+k*c,b+k*d

def exp_bounds(x):
    x=Q(x); term=Q(1); val=term
    for n in range(1,33):
        term*=x/n;val+=term
    tail=term*x/33
    return val,val+tail/(1-x/34)

# H_n-log n -1/(2n)<gamma<H_n-log n.
n0=10000
Hlo=sum((lo(Q(1,n)) for n in range(1,n0+1)),Q(0))
Hhi=sum((hi(Q(1,n)) for n in range(1,n0+1)),Q(0))
a,b=ln_bounds(n0)
glo=Hlo-b-Q(1,2*n0); ghi=Hhi-a
Clo=lo(8*exp_bounds(2*glo)[0]); Chi=hi(8*exp_bounds(2*ghi)[1])
assert Q(2537,100)<Clo<Chi<Q(2539,100)

# R=H(s)/s^2 for H=C sigma. H monotone; bound the delayed integral.
# Published brackets alpha in (5.35,5.36), beta in (4.26,4.27).
a0=Q(535,100); a1=Q(536,100); b0=Q(426,100); b1=Q(427,100)
N=10*K
HL=[Q(0)]*(N+1); HU=HL.copy(); FLo=HL.copy(); FHi=HL.copy(); fLo=HL.copy(); fHi=HL.copy()
rl=rh=Q(1)
for i in range(1,N+1):
    a=Q(i-1,K); b=Q(i,K); diff=b*b-a*a
    if b<=a0:
        if b>2:
            delta=1/(a*a)-1/(b*b)
            rl=lo(rl-delta*HU[i-2*K]);rh=hi(rh-delta*HL[i-1-2*K])
        HL[i]=lo(rl*b*b);HU[i]=hi(rh*b*b)
        assert HL[i]>0
        FLo[i]=lo(Clo/HU[i]);FHi[i]=hi(Chi/HL[i])
    elif b<=a1:
        FLo[i]=lo(FLo[i-1]*(a/b)**2);FHi[i]=FHi[i-1]
    else:
        FLo[i]=lo((a*a*FLo[i-1]+diff*fLo[i-1-K])/(b*b))
        FHi[i]=hi((a*a*FHi[i-1]+diff*fHi[i-K])/(b*b))
    FLo[i]=max(Q(1),FLo[i]);FHi[i]=min(FHi[i],FHi[i-1]) if i>1 else FHi[i]
    if b>b0:
        if b>b1:
            fLo[i]=lo((a*a*fLo[i-1]+diff*FLo[i-K])/(b*b))
        fHi[i]=hi((a*a*fHi[i-1]+diff*FHi[i-1-K])/(b*b))
    fLo[i]=max(fLo[i],fLo[i-1]);fHi[i]=min(Q(1),fHi[i]);assert FLo[i]<=FHi[i] and fLo[i]<=fHi[i]

def certify(U,V):
    start=V*(1-1/U); end=V-1
    first=int(start*K); last=int(end*K); assert end*K==last
    I=Q(0)
    for j in range(first,last):
        a=max(start,Q(j,K));b=Q(j+1,K)
        assert b>a
        I+=hi(FHi[j]*(b-a)*(1-U+U*b/V)/(V-b))
    f=fLo[int(V*K)]; threshold=hi(Q(401,100)*U-1+2*I/f)
    assert threshold<7
    return {'U':str(U),'V':str(V),'f_lower_scaled':str(f*S),'integral_upper_scaled':str(I*S),'threshold_upper_scaled':str(threshold*S)}

rows=[certify(Q(23,20),Q(10)),certify(Q(63,50),Q(29,4))]
print(json.dumps({'scale':str(S),'mesh':K,'C_lower_scaled':str(Clo*S),'C_upper_scaled':str(Chi*S),'certificates':rows,'exit':0},indent=2))
