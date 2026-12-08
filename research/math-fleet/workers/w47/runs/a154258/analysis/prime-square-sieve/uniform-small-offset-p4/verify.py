#!/usr/bin/env python3
"""Outward rational enclosures for uniform P4 extension; no floating point."""
from fractions import Fraction as Q
from math import gcd,lcm
import json,sys
K=int(sys.argv[1]) if len(sys.argv)>1 else 40000
J=int(sys.argv[2]) if len(sys.argv)>2 else 200000
S=10**18
floor=lambda x:x.numerator//x.denominator
up=lambda n,d:-(-n//d)
lo=lambda x:floor(x*S)
hi=lambda x:-floor(-x*S)
def log_bounds(x):
    x=Q(x);k=0
    while x>2:x/=2;k+=1
    def series(y):
        w=(y-1)/(y+1);a=2*sum((w**(2*j+1)/Q(2*j+1) for j in range(45)),Q(0))
        return a,a+2*w**91/(91*(1-w*w))
    a,b=series(x);c,d=series(Q(2));return a+k*c,b+k*d
def exp_bounds(x):
    assert 0<x<2
    term=val=Q(1)
    for n in range(1,40):term*=x/n;val+=term
    tail=term*x/40
    return val,val+tail/(1-x/41)
n=100000
hlo=Q(sum(S//j for j in range(1,n+1)),S)
hhi=Q(sum(up(S,j) for j in range(1,n+1)),S)
ll,lu=log_bounds(n)
eL=exp_bounds(hlo-lu-Q(1,n))[0];eU=exp_bounds(hhi-ll)[1]
C1L,C1U=lo(2*eL),hi(2*eU);C2U=hi(8*eU**2)
N=8*K
FL=[0]*(N+1);FU=FL.copy();fL=FL.copy();fU=FL.copy();HL=FL.copy();HU=FL.copy();SU=FL.copy()
RL=RU=S
for i in range(1,N+1):
    if i<=3*K:FL[i]=C1L*K//i;FU[i]=up(C1U*K,i)
    else:FL[i]=((i-1)*FL[i-1]+fL[i-1-K])//i;FU[i]=up((i-1)*FU[i-1]+fU[i-K],i)
    if i>2*K:fL[i]=((i-1)*fL[i-1]+FL[i-K])//i;fU[i]=up((i-1)*fU[i-1]+FU[i-1-K],i)
    FL[i]=max(FL[i],S);fU[i]=min(fU[i],S)
    if i>1:FU[i]=min(FU[i],FU[i-1]);fL[i]=max(fL[i],fL[i-1])
    assert FL[i]<=FU[i] and fL[i]<=fU[i]
    if i>2*K:
        den=(i-1)**2*i*i;num=K*K*(2*i-1)
        RL-=up(num*HU[i-2*K],den);RU-=num*HL[i-1-2*K]//den
    HL[i]=RL*i*i//(K*K);HU[i]=up(RU*i*i,K*K)
    assert 0<HL[i]<=HU[i]
    SU[i]=up(C2U*S,HL[i])
    if i>1:SU[i]=min(SU[i],SU[i-1])
a,b,c=Q(103,1000),Q(596,1000),Q(448,1000)
A,B=Q(2499,5000),Q(9999,10000)
first,last,split=(int(x*J) for x in (a,b,c))
assert (Q(first,J),Q(last,J),Q(split,J))==(a,b,c)
ratio=hi(1/(a*eL));I1=I2=0
for j in range(first,last):
    l,r=Q(j,J),Q(j+1,J);w=(1/l-1/b)/J
    if j<split:
        k=floor((A-r)*K/a);assert k>0
        I1+=hi(w*Q(FU[k],S))
    else:
        k=floor((B-r)*K/a);assert k>0
        I2+=hi(w*Q(SU[k]*ratio,S*S))
f=fL[floor(A*K/a)];eta=Q(1,2000)
threshold=Q(20001,10000)/b-1+(Q(I1+I2,S)+eta)/(Q(f,S)-eta)
assert threshold<4
# Exact mod-13 and mod-37 image checks and compatibility with protected cylinder.
def period(q):
    v=[];a,b=0,1
    while True:
        v.append(a);a,b=b,(a+b)%q
        if (a,b)==(0,1):return v
periods={q:period(q) for q in (2,3,5,7,13,37)}
assert all(240%len(periods[q])==0 for q in (2,3,5,7))
assert len(periods[13])==28 and len(periods[37])==76
assert gcd(240,28)==4 and gcd(lcm(240,28),76)==4
counts={}
for q in (13,37):
    v=periods[q];g=4; nchecks=0
    for i in range(g):
        for j in range(g):
            image={(x+y*y)%q for x in v[i::g] for y in v[j::g]}
            for u in range(q):
                assert {pow((x-u)%q,(q-1)//2,q) for x in image if x!=u}=={1,q-1}
                nchecks+=1
    counts[q]=nchecks
print(json.dumps(dict(scale=S,sieve_grid=K,integral_grid=J,recurrence_rows=N,integral_cells=last-first,alpha=str(a),beta=str(b),split=str(c),prime_large_level=str(A),integer_level=str(B),e_gamma_lower_scaled=lo(eL),e_gamma_upper_scaled=hi(eU),f1_lower_scaled=f,I_prime_upper_scaled=I1,I_integer_upper_scaled=I2,integer_normalizer_upper_scaled=ratio,each_error_allowance=str(eta),threshold_upper_scaled=hi(threshold),periods={q:len(v) for q,v in periods.items()},sign_checks=counts,combined_modulus=lcm(240,28,76),exit=0),indent=2))
