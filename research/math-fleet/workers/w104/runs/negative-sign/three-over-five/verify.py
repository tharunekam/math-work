"""Binary irreducibility and independent direct verification of every finite row."""
import json
import math
import sys
from pathlib import Path


def remainder(a,b):
    while a.bit_length()>=b.bit_length():
        a^=b<<(a.bit_length()-b.bit_length())
    return a


def gcd(a,b):
    while b:
        a,b=b,remainder(a,b)
    return a


def mul(a,b,f):
    v=0
    while b:
        if b&1:v^=a
        b>>=1
        a<<=1
        if a.bit_length()==f.bit_length():a^=f
    return v


def power(a,n,f):
    v=1
    while n:
        if n&1:v=mul(v,a,f)
        n>>=1
        if n:a=mul(a,a,f)
    return v


def irreducible(m,low):
    f=(1<<m)|low
    x=remainder(2,f)
    s=x
    for i in range(1,m+1):
        s=mul(s,s,f)
        if i<=m//2 and gcd(s^x,f)!=1:return False
    return s==x


def fields():
    for m in range(1,32):
        if (2**m-1)%5==0:continue
        low=next(l for l in range(1,2**m,2) if irreducible(m,l))
        print(m,low)


def tables(m,low):
    n=2**m-1; f=n+1+low
    for g in range(1,n+1):
        # Check full multiplicative order using the prime divisors of n.
        fs=[]; k=n; p=2
        while p*p<=k:
            if k%p==0:
                fs.append(p)
                while k%p==0:k//=p
            p+=1
        if k>1:fs.append(k)
        if all(power(g,n//p,f)!=1 for p in fs):break
    alog=[1]*n
    log=[0]*(n+1)
    for i in range(1,n):
        alog[i]=mul(alog[i-1],g,f);log[alog[i]]=i
    assert len(set(alog))==n
    return alog,log


def check(file):
    rows=[]
    for line in Path(file).read_text().splitlines():
        m,low,d,mx,y,attempts,*inputs=map(int,line.split())
        n=2**m-1; f=(1<<m)|low
        assert irreducible(m,low) and (5*d-3)%n==0 and d>0
        assert len(set(inputs))==len(inputs)==mx
        assert all(0<=x<=n and power(x,d,f)^power(x^1,d,f)==y for x in inputs)
        upper=8 if m%2 else 12
        if m<=18:
            alog,log=tables(m,low)
            vals=[0]+[alog[d*log[x]%n] for x in range(1,n+1)]
            cnt=[0]*(n+1)
            for x in range(0,n+1,2):cnt[vals[x]^vals[x+1]]+=2
            assert max(cnt)==mx and cnt[y]==mx
        else:
            assert mx==upper
        rows.append(dict(m=m,low=low,d=d,maximum=mx,output=y,inputs=inputs,
                         method='exhaustive (two independent computations)' if m<=18 else 'matching witnesses and proven global upper bound',
                         sampled_outputs=attempts))
    assert [r['m'] for r in rows]==[m for m in range(1,32) if m%4]
    return rows


if __name__=='__main__':
    if sys.argv[1]=='fields':fields()
    else:print(json.dumps(check(sys.argv[1]),indent=2))
