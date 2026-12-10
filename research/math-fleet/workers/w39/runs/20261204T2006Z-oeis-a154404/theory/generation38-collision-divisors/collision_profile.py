from math import gcd, prod, isqrt
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as Q
import json
from sympy import factorint

@lru_cache(None)
def fib(n):
    if n == 0: return 0,1
    a,b=fib(n//2); c=a*(2*b-a);d=a*a+b*b
    return (d,c+d) if n%2 else (c,d)
def G(n):
    a,b=fib(n); return gcd(a,b-1)
def H(n):
    r=G(n)
    for q in factorint(n):
        d=G(n//int(q))
        while (g:=gcd(r,d))>1:r//=g
    return r

def bucket(n,ws):
    u=[j for j in range(n) if gcd(j,n)==1]; d=Counter()
    for m,w in ws:
        for j in u:
            s=m*j%n
            if s==0 or n%4==0 and s==n//2 or n%8==4 and s in (n//4,3*n//4):continue
            t=(-s)%n if s%2 else (n//2-s)%n if n%4==0 else s
            d[min(s,t)]+=w
    den=len(u)*sum(w for m,w in ws)
    return d,den

def partition(n,ws,r):
    d,den=bucket(n,ws); o=[s for s in d if s%2]; e=[s for s in d if s%2==0]; base=max(d.values(),default=0)
    pairs=defaultdict(list)
    for s in o:
        for t in e:
            if d[s]+d[t]>base:pairs[d[s]+d[t]].append((s,t))
    parts=[];count=0
    vals={s:fib(s)[0]%r for s in d} if r>1 else {}
    for w in sorted(pairs,reverse=True):
        if r==1:break
        before=r
        for s,t in pairs[w]:
            if r==1:break
            count+=1;delta=vals[s]-vals[t]
            while (g:=gcd(r,delta))>1:r//=g
        if before!=r:parts.append((Q(w,den),before//r))
    if r>1:parts.append((Q(base,den),r))
    return parts,count

def candidates(n,T):
    j=1
    while True:
        a=j*n+1 if n%4 else (j*n//2-1 if j%2 else j//2*n+1)
        if a>T and a%5 in ((1,4) if a%n==1 else (2,3)):yield a
        j+=1

def capacity(n,r,T):
    v=1;k=0
    for a in candidates(n,T):
        if v*a>r:return k
        v*=a;k+=1

def remove_small(n,r,T=10**6):
    small=[]
    for a,b in [(n+1,n)]+([(n//2-1,n)] if n%4==0 else []):
        for p in range(a,T+1,b):
            if p>1 and r%p==0:
                assert all(p%d for d in range(2,isqrt(p)+1)),(n,p)
                small.append(p)
                while r%p==0:r//=p
    return r,small

if __name__=='__main__':
    wslist=[[(3,9),(6,8),(9,3),(12,4)],[(1,14),(2,13),(4,10)]]
    for n in [262,266,630,1008,274,278,298,302,306,330,342,378,420,504,630]:
        r,small=remove_small(n,H(n));
        if r==1:continue
        for ws in wslist:
            parts,c=partition(n,ws,r);d,den=bucket(n,ws)
            old=Q(max((w for s,w in d.items() if s%2),default=0)+max((w for s,w in d.items() if s%2==0),default=0),den)
            print(n,'bits',r.bit_length(),'old',old,'oldcap',capacity(n,r,10**6),'parts',[(str(w),v.bit_length(),capacity(n,v,10**6)) for w,v in parts],'gcds',c,flush=True)
