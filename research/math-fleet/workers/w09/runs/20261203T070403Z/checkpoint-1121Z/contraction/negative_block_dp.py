"""Exact full-chain coefficients for the two competing Hessian blocks."""
from functools import lru_cache
from math import comb
import sys
import random
import json
import time
from pathlib import Path

@lru_cache(maxsize=100000)
def C(n,k):
    return comb(n,k) if n>=k>=0 else 0

def factor(a,e,position,k,h):
    # Number of ways to extract degree e in this gap when the split pair h_j
    # puts j=0,...,h extra units on b. Only the intermediate suffix sees j.
    if position==k+1:
        return C(a+h+1,e+1)-C(a,e+1)
    return C(a+(h if position<=k else 0),e)

def values(n,k,m):
    r=2*n-2
    assert len(m)==n and sum(m)==n*r-2
    levels=[]
    # Merge inputs with the same value once zero-exponent gap variables are
    # suppressed. Mark the (possibly merged) pair.
    for i in range(n):
        if i==0 or m[i]>0:levels.append([i,i,m[i]])
        else:levels[-1][1]=i
    def extract(base,e,lo,h):
        if lo==k+1:return C(base+h+1,e+1)-C(base,e+1)
        return C(base+(h if lo<=k else 0),e)
    same=not any(lo==k+1 for lo,_,_ in levels)
    dp={0:1}; mt=0
    for lo,hi,e in reversed(levels[1:]):
        size=hi-lo+1
        nd={}
        for u,v in dp.items():
            for c in range(r-u):
                w=c+u
                f=extract(n*w-mt,e,lo,n-2)
                if f:nd[w]=nd.get(w,0)+v*C(r-1-u,c)*size**c*f
        mt+=e;dp=nd
    L=sum(v*(levels[0][1]+1)**(r-1-u) for u,v in dp.items())*(n-1 if same else 1)
    Z=0
    for s in range(n-1):
        dp={0:1};mt=0
        for lo,hi,e in reversed(levels[1:]):
            slots=hi-lo+1; sz=slots-int(lo<=k<=hi)-int(lo<=k+1<=hi)
            count=n-lo-int(k>=lo)-int(k+1>=lo)
            rem=n-2-count
            nd={}
            for u,v in dp.items():
                for c in range(max(0,s-u-rem),min(sz,s-u)+1):
                    w=u+c
                    f=extract(2*s*(n-lo)+2*n*(count-w)-mt,e,lo,r)
                    if f:nd[w]=nd.get(w,0)+v*C(sz,c)*f
            mt+=e;dp=nd
        hi=levels[0][1]
        sz=hi+1-int(k<=hi)-int(k+1<=hi)
        Z+=sum(v*C(sz,s-u) for u,v in dp.items())
    Z*=r+1 if same else 1
    return 2**n*r*n*L,2*n**(r+1)*Z

def targeted(n,reps=600):
    rnd=random.Random(6567+n); mmax=n*(2*n-2)-2
    best=(0,None);neg=0
    groups=['dense','compressed','balanced','few_lower','subset','late']
    start=time.monotonic()
    for it in range(reps):
        k=rnd.randrange(n-1)
        mode=groups[it%len(groups)]
        if mode=='dense':
            cuts=sorted(rnd.sample(range(mmax+n-1),n-1))
            m=[b-a-1 for a,b in zip([-1]+cuts,cuts+[mmax+n-1])]
        elif mode=='balanced':
            m=[2*n+rnd.randint(-4,4) for _ in range(n)]
            while sum(m)>mmax:
                pos=rnd.randrange(n)
                if m[pos]:m[pos]-=1
            m[0]+=mmax-sum(m)
        elif mode=='subset':
            s=rnd.randrange(n-1);sel=set(rnd.sample([i for i in range(n) if i not in (k,k+1)],s))
            j=rnd.randrange(2*n-1)
            m=[2*n+2*s-2*n*(i in sel) for i in range(n)]
            m[k]=2*s+j;m[k+1]=2*s+2*n-2-j
            for i in range(1,n):
                d=rnd.randrange(m[i]+1)//4;m[i]-=d;m[i-1]+=d
        else:
            active=sorted(set([0]+[rnd.randrange(n) for _ in range(rnd.randint(2,min(9,n)))]))
            m=[0]*n;rest=mmax
            for pos in reversed(active[1:]):
                a=(rnd.randrange(min(rest,4*n)+1) if mode=='few_lower' else rnd.randrange(rest+1))
                m[pos]=a;rest-=a
            m[0]=rest
        a,b=values(n,k,m)
        if a and b/a>best[0]:best=(b/a,(k,m))
        if b>a:
            print(json.dumps(dict(n=n,k=k,m=m,L=a,Z=b,negative=True)),flush=True);neg+=1
            break
    print(json.dumps(dict(n=n,trials=it+1,negative=neg,best=best,seconds=round(time.monotonic()-start,2))),flush=True)
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):targeted(n)
