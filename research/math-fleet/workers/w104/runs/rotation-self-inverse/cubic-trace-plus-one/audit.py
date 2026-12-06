from math import gcd
from collections import Counter
import json

def mul(a,b,p,n):
    z=0
    while b:
        if b&1:z^=a
        b>>=1;a<<=1
        if a>>n:a^=p
    return z

def field(n):
    M=(1<<n)-1
    for p in range((1<<n)|1,1<<(n+1),2):
        # A full-period element enumerates every nonzero polynomial.
        for g in range(2,min(M+1,30)):
            e=[1];x=g
            while x!=1 and x and len(e)<M:
                e.append(x);x=mul(x,g,p,n)
            if x==1 and len(e)==M and len(set(e))==M:
                return p,g,e,{a:i for i,a in enumerate(e)}
    raise RuntimeError(n)

def audit(n):
    p,g,e,L=field(n);M=len(e);counts=Counter();examples=[];distinct=[]
    for d in range(1,M):
        if gcd(d,M)!=1:continue
        A=gcd(d-1,M);B=gcd(d+1,M)
        counts['units']+=1
        inv=d*d%M==1
        if inv:counts['involutions']+=1
        for j in range(1,(B+1)//2):
            t=e[j*(M//B)];u=e[-j*(M//B)%M];a=1^t^u
            if not a or L[a]*A%M:continue
            k=e[(-2*L[a])%M]
            c=mul(k,e[3*L[t]%M],p,n)
            v=mul(k,e[3*L[u]%M],p,n)
            r=t^u
            pts=[1,a,t,u,c,v]
            assert len(set(pts))==6 and r and 1^a==r and c^v==r
            def pw(x):return e[L[x]*d%M] if x else 0
            z=e[-L[r]%M];ys=[mul(x,z,p,n) for x in pts]
            assert len(set(ys))==6 and all(pw(x)^pw(x^1)==e[L[r]*(1-d)%M] for x in ys)
            counts['certificates']+=1
            if inv:counts['involution_certificates']+=1
            if A+B<=4*(M//A):counts['pass_basic_budget_certificates']+=1
            if len(examples)<5:examples.append([d,A,B,t,u,a,*ys])
            distinct.append(d)
    counts['excluded_exponents']=len(set(distinct))
    return dict(n=n,poly=p,generator=g,counts=dict(counts),examples=examples)
if __name__=='__main__':
    rows=[audit(n) for n in range(2,13)]
    total=dict(sum((Counter(r['counts']) for r in rows),Counter()))
    assert total=={'units':5032,'involutions':56,'certificates':779,'involution_certificates':99,'pass_basic_budget_certificates':755,'excluded_exponents':294}
    print(json.dumps(rows,indent=2));print('TOTAL',total)
