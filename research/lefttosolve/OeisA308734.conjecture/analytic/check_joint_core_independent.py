from collections import defaultdict
from fractions import Fraction
from math import isqrt, lcm

def primes(n):
    s=bytearray(b'\1')*(n+1);s[:2]=b'\0\0'
    for q in range(2,isqrt(n)+1):
        if s[q]:s[q*q:n+1:q]=b'\0'*((n-q*q)//q+1)
    return [q for q in range(2,n+1) if s[q]]

def factor(n):
    f={};q=2
    while q*q<=n:
        while n%q==0:f[q]=f.get(q,0)+1;n//=q
        q+=1
    if n>1:f[n]=1
    return f

def order(a,p):
    n=p-1
    for q in factor(n):
        while n%q==0 and pow(a,n//q,p)==1:n//=q
    return n

def subgroup(a,h,H,p):
    g=pow(a,h//H,p);x=1;out=[]
    for _ in range(H):out.append(x);x=x*g%p
    assert x==1 and len(set(out))==H
    return out

def exact(p,h,j,H,J):
    a,b=9,25
    if H>J:a,b,h,j,H,J=b,a,j,h,J,H
    if H==1:return 1
    A=subgroup(a,h,H,p);B=subgroup(b,j,J,p)
    lab=[-1]*p
    for x in range(1,(p+1)//2):
        z=x*x%p
        if lab[z]!=-1:continue
        for y in B:lab[z*y%p]=z
    assert sum(c!=-1 for c in lab)==(p-1)//2
    seen=bytearray(p);mx=0
    for n in range(1,p):
        if seen[n]:continue
        counts={}
        for x in A:
            seen[n*x%p]=1;c=lab[(n-x)%p]
            if c!=-1:
                counts[c]=counts.get(c,0)+1;mx=max(mx,counts[c])
    assert sum(seen)==p-1
    return mx

rows=[];rough=defaultdict(Fraction)
for p in primes(100000):
    if p<=3 or p%4!=3:continue
    h=order(9,p);j=order(25,p);q=max(factor(lcm(h,j)))
    H=q**factor(h).get(q,0);J=q**factor(j).get(q,0)
    f=Fraction(1,h if q==3 else max(H,J));rough[q]+=f
    rows.append((p,h,j,q,H,J,f))
G=defaultdict(Fraction);checks=0
for p,h,j,q,H,J,f in rows:
    if q!=3 and rough[q]>=Fraction(3,4):
        f=Fraction(exact(p,h,j,H,J),H*J);checks+=1
    G[q]+=f
assert len(rows)==4807 and len(G)==1501 and checks==648
assert all(v<1 for v in G.values())
assert max(G.values())==Fraction(5138270,5764801)
print('primes',len(rows),'blocks',len(G),'exact maxima',checks)
print('maximum',max(G.values()),'at',max(G,key=G.get))
print('q=3',G[3], 'all blocks < 1:',all(v<1 for v in G.values()))
