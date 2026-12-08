from itertools import combinations, product
from math import gcd, isqrt
from collections import Counter
import json

def mul(z,w):
    return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]
def conj(z): return z[0],-z[1]
def norm(z): return z[0]**2+z[1]**2
def prod(zs):
    z=(1,0)
    for w in zs: z=mul(z,w)
    return z
def divide(z,w):
    h=mul(z,conj(w)); p=norm(w)
    assert h[0]%p==h[1]%p==0
    return h[0]//p,h[1]//p

def block(lo,m):
    out=[]; p=lo
    while len(out)<m:
        if p%4==1 and all(p%d for d in range(2,isqrt(p)+1)):
            for a in range(1,isqrt(p)+1,2):
                b=isqrt(p-a*a)
                if a*a+b*b==p:
                    out.append((p,(a,b)));break
        p+=1
    return out

def experiment(mode,m,t,k,u):
    blocks=[block(lo,m) for lo in (101,1009,10009)[:k]]
    factors=sum(blocks,[]); primes=[p for p,_ in factors]
    q=1
    for p in primes:q*=p
    choices=list(combinations(range(m),t)); l=len(choices)
    if mode=='full': words=product(range(l),repeat=k)
    elif mode=='latin': words=((a,b,(a+b)%l) for a,b in product(range(l),repeat=2))
    else: words=((a,)*k for a in range(l))
    supports=[frozenset(j*m+i for j,c in enumerate(w) for i in choices[c]) for w in words]
    n=len(supports); d=min(len(a-b) for a,b in combinations(supports,2))
    # Quotient reconstruction, rather than direct product coordinates.
    da=[prod(conj(factors[i][1]) for i in s) for s in supports]
    db=list(map(conj,da)); aa=[divide((u*q,0),a) for a in da]; bb=[divide((0,q),b) for b in db]
    assert len(set(aa+bb))==2*n
    palette=set(); gg=0; hist=Counter(); bad=0; maxgood=0; crt=0; overlap=0
    for i,(a,s) in enumerate(zip(aa,supports)):
        good=set(); pin=0
        for j,(b,v) in enumerate(zip(bb,supports)):
            label=norm(a)+norm(b)-2*(a[0]*b[0]+a[1]*b[1]); palette.add(label);gg=gcd(gg,label)
            inter=s&v; outside=v-s; neither=set(range(k*m))-(s|v)
            assert all(label%primes[p] for p in inter)
            assert all(label%primes[p]==0 for p in s^v)
            assert all(label%(primes[p]**2)==0 for p in neither)
            z=(u*db[j][0]+da[i][1],u*db[j][1]-da[i][0]); e=0
            for p in outside:
                pp=primes[p]; w=mul(z,factors[p][1]); test=w[0]%pp==w[1]%pp==0
                assert test==(label%(pp*pp)==0); e+=test
            crt+=len(outside);overlap+=len(inter);hist[e]+=1
            if e>=d: bad+=1
            else:
                assert label not in good;good.add(label);pin+=1
        maxgood=max(maxgood,pin)
    err=sum(e*c for e,c in hist.items());assert len(palette)>=maxgood and len(palette)*n>=n*n-bad and bad*d<=err
    assert all(gg%p for p in primes)
    return [mode,m,t,k,u,n,len(palette),err,bad,maxgood,d,crt,overlap],gg,dict(hist)

if __name__=='__main__':
    specs=[('full',5,2,2,1),('full',5,2,2,3),('full',6,3,2,1),('full',6,3,2,3),('latin',6,3,3,1),('latin',6,3,3,5),('diagonal',6,3,3,1),('diagonal',6,3,3,3)]
    print(json.dumps([experiment(*s) for s in specs],indent=2))
