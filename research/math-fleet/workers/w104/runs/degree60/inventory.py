"""Generate the five projected base classes and choose representatives up to inversion."""
from math import gcd,lcm
from pathlib import Path
import sys

def orbit(x,n):
    return {(x<<i)%(2**n-1) for i in range(n)}

def standard(n):
    m=n//2; M=2**n-1
    ds={M-1}
    if m%2:
        for j in range(1,m):
            if gcd(j,n)==2:
                ds.update((2**j+1,2**(2*j)-2**j+1))
    elif m%4==2:
        ds.add(2**m+2**(m//2)+1)
    ds.update([pow(d,-1,M) for d in ds])
    return {min(orbit(d,n)) for d in ds}

def crt(a,m,b,n):
    g=gcd(m,n)
    if (a-b)%g: return None
    return (a+m*((b-a)//g*pow(m//g,-1,n//g)%(n//g)))%lcm(m,n)

def allowed(s):
    by_degree={}
    for n in (12,20):
        ds=set.union(*(orbit(x,n) for x in standard(n)))
        k=n//2
        by_degree[n]={d%(2**k+1) for d in ds if (d-s)%(2**k-1)==0}
    return sorted({r for u in by_degree[12] for v in by_degree[20] if (r:=crt(u,65,v,1025)) is not None})

def slopes(s):
    q=2**30; H=q+1
    for c in allowed(s):
        for r in range(c,H//2+1,13325):
            if gcd(r,H)==1: yield r

if __name__=='__main__':
    q=2**30; A=q-1; H=q+1
    ss=[s for s in standard(30) if allowed(s)]
    assert len(ss)==5 and all(sum(1 for _ in slopes(s))==79200 for s in ss)
    bases=(17,16385,A-1)
    assert {min(orbit(s,30)) for s in bases}|{min(orbit(pow(s,-1,A),30)) for s in bases}==set(ss)
    count=0
    with Path(sys.argv[1]).open('w') as target:
        for s in bases:
            for r in sorted(slopes(s)):
                ri=pow(r,-1,H)
                if s==A-1 and r>min(ri,H-ri): continue
                d=s+A*((r-s)*pow(A,-1,H)%H)
                print(s,r,d,file=target); count+=1
    assert count==198002
    print('projected=396000 representative_classes=198002')
