"""Certified all-height intersections of two prescribed Pell denominator sequences."""
from functools import lru_cache
from itertools import combinations
import argparse
import json
from math import gcd,isqrt
from pathlib import Path

BITS=1024
S=1<<BITS
def ce(a,b):return -(-a//b)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def div(a,b):
    assert a[0]>=0 and b[0]>0
    return a[0]*S//b[1],ce(a[1]*S,b[0])

@lru_cache(None)
def log_atanh(num,den):
    assert 0<=3*num<=den
    v0=num*S//den;v1=ce(num*S,den)
    v20=v0*v0//S;v21=ce(v1*v1,S)
    z0,z1=v0,v1
    lo=hi=0
    for k in range(BITS//3+10):
        lo+=z0//(2*k+1);hi+=ce(z1,2*k+1)
        z0=z0*v20//S;z1=ce(z1*v21,S)
    return 2*lo,2*hi+2

@lru_cache(None)
def log_scaled(t):
    assert t>=S
    k=t.bit_length()-1-BITS
    base=S<<k
    lo,hi=log_atanh(t-base,t+base)
    l2,h2=log_atanh(1,3)
    return k*l2+lo,k*h2+hi

@lru_cache(None)
def log_alpha(y):
    v=isqrt(y*S*S)+isqrt((y+1)*S*S)
    return log_scaled(v)[0],log_scaled(v+2)[1]

def multiplier_hits(y,z,K):
    out=[];P=y+1;u=isqrt(P)
    # k odd uses F_j(P), starting with k=1 and j=0.
    h,hn=1,4*P-1
    odd=[]
    for k in range(1,K+1,2):
        odd.append((k,h));h,hn=hn,(4*P-2)*hn-h
    reps=odd
    if u*u==P:
        r,s=1,2*u
        for k in range(2,K+1):
            if k%2==0:reps.append((k,s))
            r,s=s,2*u*s-r
    for k,h in reps:
        v=(1+z)*(1+z*h*h)
        if isqrt(v)**2==v:out.append(h)
    return sorted(out)

def solve(y,z):
    assert 0<y<z
    A=y*(1+y);B=z*(1+z);g=gcd(A,B)
    p=isqrt(A//g);q=isqrt(B//g)
    if p*p==A//g and q*q==B//g:
        norm=abs(q*q*(1+y)-p*p*(1+z))
        assert norm>0
        # The larger of the two signed linear factors is at least h and at most norm.
        # h grows at least 2^(k-2) with k for all eligible k.
        K=norm.bit_length()+3
        return dict(method='split',K=K,norm=norm,multipliers=multiplier_hits(y,z,K))
    al,bl=log_alpha(y),log_alpha(z)
    tau=div(al,bl);u=div(sub(log_scaled(z*S),log_scaled(y*S)),bl);mu=u[0]//2,ce(u[1],2)
    C=10**18*(32*(z.bit_length()+1))**3;M=C*C
    a,b=tau[0]+tau[1],2*S
    pm2,pm1,qm2,qm1=0,1,1,0
    while b:
        cf,rem=divmod(a,b);a,b=b,rem
        num,den=cf*pm1+pm2,cf*qm1+qm2;pm2,pm1,qm2,qm1=pm1,num,qm1,den
        if den<=6*M:continue
        ml,mh=den*mu[0],den*mu[1]
        near=(ml+mh+S)//(2*S)
        lo,hi=ml-near*S,mh-near*S
        if lo*hi<=0 or max(abs(lo),abs(hi))*2>S:continue
        delta=max(abs(den*tau[0]-num*S),abs(den*tau[1]-num*S))
        eps=min(abs(lo),abs(hi))-M*delta
        if eps*1000<=S:continue
        K=((3000*den).bit_length()+1)//2+1
        return dict(method='log',M=M,p=num,q=den,mu_nearest=near,eps_thousandths=eps*1000//S,K=K,multipliers=multiplier_hits(y,z,K))
    raise RuntimeError(('precision',y,z))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('sources',type=Path);ap.add_argument('output',type=Path)
    args=ap.parse_args()
    raw=args.sources.read_text()
    data=json.loads(raw) if raw.lstrip().startswith('[') else [json.loads(s) for s in raw.splitlines()]
    with args.output.open('w') as out:
        for original in data:
            abc=original['abc'];xs=sorted(original['marks'])
            for c in abc:
                for x,y in combinations(xs,2):
                    r=solve(c*x,c*y)
                    print(json.dumps(dict(abc=abc,c=c,marks=[x,y],**r),separators=(',',':')),file=out,flush=True)
