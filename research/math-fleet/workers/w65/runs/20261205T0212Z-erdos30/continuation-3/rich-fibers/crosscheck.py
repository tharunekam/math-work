"""Exact cross-correlation and integer-label obstructions for Bose chart multipliers."""
from collections import Counter
from itertools import combinations
from math import gcd
import json


def prime_factors(n):
    fs=[]
    k=2
    while k*k<=n:
        if n%k==0:
            fs.append(k)
            while n%k==0:n//=k
        k+=1
    return fs+([n] if n>1 else [])


def mul(x,y,poly):
    out=0
    degree=poly.bit_length()-1
    while y:
        if y&1:out^=x
        y>>=1;x<<=1
        if x>>degree:x^=poly
    return out


def power(x,n,poly):
    y=1
    while n:
        if n&1:y=mul(x,y,poly)
        x=mul(x,x,poly);n>>=1
    return y


def table(n):
    q=2**n; v=q*q-1; fs=prime_factors(v)
    for pol in range(v+2,2*(v+1),2):
        if power(2,v,pol)==1 and all(power(2,v//p,pol)!=1 for p in fs):
            break
    else:raise ValueError(n)
    logs={};xs=[];x=1
    for j in range(v):
        logs[x]=j;xs.append(x)
        x=mul(x,2,pol)
    assert x==1 and len(logs)==v
    subfield=[0]+xs[::q+1]
    D=sorted(logs[x^2] for x in subfield)
    assert len(D)==q
    L={(a-b)%v for a in D for b in D if a!=b}
    assert L==set(range(v))-set(range(0,v,q+1))
    return D,pol


def correlation(n,u,D):
    q=2**n;v=q*q-1
    assert gcd(u,v)==1
    profile=Counter((a-u*b)%v for a in D for b in D)
    hist=Counter(profile.values());hist[0]=v-len(profile)
    assert sum(c*h for c,h in hist.items())==q*q
    assert sum(c*(c-1)*h for c,h in hist.items())==q*(q-1)
    for delta in set([0,1,q,q+1,2*q+2,v-1]):
        pt=sum(c*profile[(t+delta)%v] for t,c in profile.items())
        assert pt==q*q+1+(q*q if delta==0 else 0)-(q+1 if delta%(q+1)==0 else 0)
    return dict(n=n,q=q,unit=u,period=v,histogram={c:hist[c] for c in sorted(hist)},max_overlap=max(hist),
                excess_over_eight=sum(max(c-8,0)*h for c,h in hist.items()),
                index=v//gcd(v,u-1))


if __name__=='__main__':
    output=[]
    for n in [3,4,5,6,7,8,9]:
        q=2**n;v=q*q-1;D,poly=table(n)
        u=next(1+k*(v//3) for k in (1,2) if gcd(1+k*(v//3),v)==1)
        assert u not in {(sgn*pow(2,j,v))%v for j in range(2*n) for sgn in [-1,1]}
        for t in sorted({u}|({65} if n in (3,9) else set())):
            row=correlation(n,t,D)
            row['primitive_polynomial']=hex(poly)
            output.append(row)
    print(json.dumps(output,indent=2))
