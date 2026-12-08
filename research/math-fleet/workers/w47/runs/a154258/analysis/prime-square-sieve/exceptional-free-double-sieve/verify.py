#!/usr/bin/env python3
"""Exact outward-rounded enclosures for the split-sieve P4 threshold.
No floating-point arithmetic is used. Classical sieve hypotheses are separate.
"""
from fractions import Fraction as Q
import json, sys
K=int(sys.argv[1]) if len(sys.argv)>1 else 20000
J=int(sys.argv[2]) if len(sys.argv)>2 else 100000
assert K%100==0 and J%200==0
S=10**18
floor=lambda x: x.numerator//x.denominator
ceil=lambda x: -floor(-x)
def up(n,d):return -(-n//d)
def lower(x):return floor(x*S)
def upper(x):return ceil(x*S)
def log_bounds(x):
    x=Q(x);k=0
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
# Integral comparison gives H_n-log n-1/n < gamma < H_n-log n.
n=100000
hlo=Q(sum(S//j for j in range(1,n+1)),S)
hhi=Q(sum(up(S,j) for j in range(1,n+1)),S)
ll,lu=log_bounds(n)
eL=exp_bounds(hlo-lu-Q(1,n))[0];eU=exp_bounds(hhi-ll)[1]
C1L,C1U=lower(2*eL),upper(2*eU)
C2U=upper(8*eU**2)
assert Q(1781,1000)<eL<eU<Q(1782,1000)
N=8*K
FL=[0]*(N+1);FU=FL.copy();fL=FL.copy();fU=FL.copy()
HL=FL.copy();HU=FL.copy();SU=FL.copy()
# For H(s)=8 exp(2 gamma) sigma_2(s), H=s^2 until s=2 and
# (H(s)/s^2)'=-2 H(s-2)/s^3. H is increasing (a CDF).
RL=RU=S
for i in range(1,N+1):
    if i<=3*K:
        FL[i]=C1L*K//i;FU[i]=up(C1U*K,i)
    else:
        FL[i]=((i-1)*FL[i-1]+fL[i-1-K])//i
        FU[i]=up((i-1)*FU[i-1]+fU[i-K],i)
    if i>2*K:
        fL[i]=((i-1)*fL[i-1]+FL[i-K])//i
        fU[i]=up((i-1)*fU[i-1]+FU[i-1-K],i)
    FL[i]=max(FL[i],S);fU[i]=min(fU[i],S)
    if i>1:FU[i]=min(FU[i],FU[i-1]);fL[i]=max(fL[i],fL[i-1])
    assert FL[i]<=FU[i] and fL[i]<=fU[i]
    if i>2*K:
        den=(i-1)**2*i*i
        num=K*K*(2*i-1)
        RL-=up(num*HU[i-2*K],den)
        RU-=num*HL[i-1-2*K]//den
    HL[i]=RL*i*i//(K*K);HU[i]=up(RU*i*i,K*K)
    assert 0<HL[i]<=HU[i]
    SU[i]=up(C2U*S,HL[i])
    if i>1:SU[i]=min(SU[i],SU[i-1])

a,b,c=Q(9,100),Q(61,100),Q(91,200)
# Prime level X^.4999, reserve X^.0001 for the small prime sieve.
# Integer level X^.9999.
A,B=Q(2499,5000),Q(9999,10000)
first,last=int(a*J),int(b*J)
assert a*J==first and b*J==last and c*J==int(c*J)
# (x/M) prod_{p<z}(1-1/p) tends to exp(-gamma)/a.
ratio=upper(1/(a*eL))
I1=I2=0
for j in range(first,last):
    l,r=Q(j,J),Q(j+1,J)
    w=(1/l-1/b)/J
    if r<=c:
        k=floor((A-r)*K/a);assert k>0
        I1+=upper(w*Q(FU[k],S))
    else:
        assert l>=c
        k=floor((B-r)*K/a);assert k>0
        I2+=upper(w*Q(SU[k]*ratio,S*S))
f=fL[floor(A*K/a)]
# Explicit allowances for the model-transfer error in the denominator
# and for all upper-sieve/character-prime errors in the numerator.
eta=Q(1,2000)
f_safe=Q(f,S)-eta
I_safe=Q(I1+I2,S)+eta
threshold=Q(20001,10000)/b-1+I_safe/f_safe
assert threshold<4
# Exact period and character-avoidance cylinders.
def fibpair_mod(k,q):
    u,v=0,1
    for _ in range(k):u,v=v,(u+v)%q
    return u,v
for q in [2,3,5,7]:assert fibpair_mod(240,q)==(0,1)
assert fibpair_mod(28,13)==(0,1)
P=1680
assert P%240==P%28==0
sign=[]
for s in [241,961]:
    assert (s-1)%240==0
    d=(fibpair_mod(s,13)[0]-fibpair_mod(1,13)[0])%13
    assert d!=0
    sign.append({'s':s,'d_mod_13':d,'legendre':1 if pow(d,6,13)==1 else -1})
assert [x['legendre'] for x in sign]==[1,-1]
print(json.dumps({'scale':S,'sieve_grid':K,'integral_grid':J,'recurrence_rows':N,'integral_cells':last-first,'alpha':str(a),'beta':str(b),'split':str(c),'prime_large_level':str(A),'integer_level':str(B),'e_gamma_lower_scaled':lower(eL),'e_gamma_upper_scaled':upper(eU),'f1_lower_scaled':f,'I_prime_upper_scaled':I1,'I_integer_upper_scaled':I2,'integer_normalizer_upper_scaled':ratio,'each_error_allowance':str(eta),'threshold_upper_scaled':upper(threshold),'exceptional_character_cylinders':sign,'exit':0},indent=2))
