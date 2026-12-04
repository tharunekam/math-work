from math import gcd, prod, isqrt
import json
W=360360; P=67567; Q=47
D=8*W*17*19*23*29*31
A=16*P; B=P*Q**2; T=5*(D+2)*(2*D+1)
def prime(p):
    return p>=2 and (p==2 or (p%2==1 and all(p%d for d in range(3,isqrt(p)+1,2))))
def factor(n):
    assert n>0
    out={};p=2
    while p*p<=n:
        while n%p==0:out[p]=out.get(p,0)+1;n//=p
        p=3 if p==2 else p+2
    if n>1:out[n]=out.get(n,0)+1
    return out
def tau(n):return prod(e+1 for e in factor(n).values())
def divisors(n):
    ds=[1]
    for p,e in factor(n).items():ds=[a*p**j for a in ds for j in range(e+1)]
    return sorted(ds)
assert prime(P) and prime(Q) and gcd(D+1,2*D)==1
assert D%W==D%64==D%17==0
assert (A*pow(B,D,W)+T-2)%W==0
assert (A*pow(B,D,64)+T-2)%64==56
assert (A*pow(B,D,17)+T-2)%17==16
assert T>A+2 and 2**92>T+A
minus=[];plus=[]
for x in divisors(2*D):
    p=x+1
    if p==2 or p>10**9 or p in (P,Q) or not prime(p):continue
    r=pow(B,D,p)
    if r==1 and len(minus)<92:minus.append(p)
    if r==p-1 and len(plus)<92:plus.append(p)
    if len(minus)==len(plus)==92:break
assert len(set(minus))==len(set(plus))==92
assert all(pow(B,D,p)==1 for p in minus)
assert all(pow(B,D,p)==p-1 for p in plus)
checks=0
for b in (3,5,7,9,15):
    for a in (1,2,4):
        for c in (1,min(factor(b)),b):
            for e in (1,11,13):
                assert gcd(b,e)==1
                for d in (2,4,6,8):
                    aa=2**a*c*e;r=aa*b**d
                    v=factor(d)[2];u=d//2**v
                    assert tau(r-aa)>=(a+v+3)*tau(c)*2**(tau(d)-2)
                    assert tau(r+aa)>=(a+2)*tau(c)*2**tau(u)
                    checks+=1
families=0
for s in range(2,102):
    h=s+3;d=8*W*17**h*19**h
    tt=5*(d+2)*prod(i*d+1 for i in range(2,s+1))
    assert gcd(d+1,2*d)==1 and tt>A+2
    assert (A+tt-2)%W==0 and (A+tt-2)%64==56 and (A+tt-2)%17==16
    assert 48*(h+1)**2>max(tt.bit_length(),A.bit_length())+1
    families+=1
print(json.dumps({'D':str(D),'B':str(B),'T':str(T),'A':str(A),'lower_bound':str(2**92),'minus':minus,'plus':plus,'small_neighbor_checks':checks,'family_threshold_checks':families},separators=(',',':')))
