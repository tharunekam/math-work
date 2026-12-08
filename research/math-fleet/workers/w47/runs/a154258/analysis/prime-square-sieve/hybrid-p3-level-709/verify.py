#!/usr/bin/env python3
"""Directed integer bounds for mixed linear/integer Selberg Richert integrals.
Analytic distribution and model-transfer hypotheses are NOT checked here.
The recurrence is the previously audited W47 recurrence, now evaluated
with cellwise selection of the sharper of the two rigorous upper bounds.
"""
from fractions import Fraction as Q
import json,sys
K=int(sys.argv[1]) if len(sys.argv)>1 else 50000
J=int(sys.argv[2]) if len(sys.argv)>2 else 200000
S=10**22
floor=lambda x:x.numerator//x.denominator
up=lambda n,d:-(-n//d)
lo=lambda x:floor(x*S)
hi=lambda x:-floor(-x*S)
def log_bounds(x):
    x=Q(x); k=0
    while x>2:x/=2;k+=1
    def series(y):
        w=(y-1)/(y+1); a=2*sum((w**(2*j+1)/Q(2*j+1) for j in range(45)),Q(0))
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
N=9*K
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

def certify(label,A,a,b,target):
    B=Q(9999,10000);rho=Q(1,10000);eta=Q(1,10000)
    first,last=int(a*J),int(b*J)
    assert (Q(first,J),Q(last,J))==(a,b)
    ratio=hi(1/(a*eL));I=0;nc=[0,0];maxlinear=Q(0)
    # For model transfer we only use the linear bound on cells with
    # level exponent at least .01, ensuring a compact positive level interval.
    for j in range(first,last):
        l,r=Q(j,J),Q(j+1,J);w=(1/l-1/b)/J
        k=floor((B-r)*K/a);assert 0<k<=N
        iv=Q(SU[k]*ratio,S*S)
        v=iv;kind=1
        if A-r>=Q(1,100):
            k=floor((A-r)*K/a);assert 0<k<=N
            pv=Q(FU[k],S)
            if pv<=iv:v=pv;kind=0;maxlinear=r
        I+=hi(w*v);nc[kind]+=1
    f=fL[floor(A*K/a)];assert Q(f,S)>eta
    threshold=Q(20001,10000)/b-1+(Q(I,S)+eta)/(Q(f,S)-eta)
    assert threshold<target, (label, float(threshold))
    return dict(label=label,alpha=str(a),beta=str(b),prime_large_level=str(A),prime_total_level=str(A+rho),integer_level=str(B),f1_lower_scaled=f,I_upper_scaled=I,linear_cells=nc[0],integer_cells=nc[1],max_linear_endpoint=str(maxlinear),threshold_upper_scaled=hi(threshold),target=target,each_error_allowance=str(eta))
rows=[certify('BV-P4',Q(2499,5000),Q(104,1000),Q(595,1000),4),certify('conditional-P3-low-level',Q(708,1000),Q(137,1000),Q(705,1000),3),certify('conditional-P3-same-roughness',Q(718,1000),Q(17,100),Q(697,1000),3)]
print(json.dumps(dict(scale=S,sieve_grid=K,integral_grid=J,recurrence_rows=N,e_gamma_lower_scaled=lo(eL),e_gamma_upper_scaled=hi(eU),rows=rows,exit=0),indent=2))
