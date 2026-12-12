"""Independent exact fan replay: enumerate Pythagorean representations by isqrt.
No Gaussian-word multiplication; rational distances use reduced ordinate fractions.
"""
from math import gcd, lcm, isqrt, prod
import json

seeds = [(2,1),(3,2),(4,1),(5,2),(6,1),(5,4),(7,2)]
results=[]
edges=0
quotient_checks=0
for k in range(2,8):
    Q=prod(a*a+b*b for a,b in seeds[:k])
    parity=(1-sum(a%2==0 for a,b in seeds[:k]))%2
    slopes=[]
    for v in range(1,isqrt(Q)+1):
        u=isqrt(Q-v*v)
        if v%2==parity and u>0 and v*v+u*u==Q and gcd(u,v)==1:
            slopes.append((u,v))
    assert len(slopes)==2**(k-1)
    D=lcm(*(v for u,v in slopes))
    for m in (2,4,8):
        A=[]
        for j in range(1,m+1):
            for u,v in slopes:
                g=gcd(j,v)
                A.append((j,j*u//g,v//g))
        n=len(A)
        cases=[]
        for sx,sy in ((-1,1),(-1,-1),(1,-1)):
            labels=set(); paired=set(); g=0; pins=[]
            for i,(a,u,w) in enumerate(A):
                row=set()
                for t,(b,z,v) in enumerate(A):
                    L=lcm(v,w)
                    Y=u*(L//w)-sy*z*(L//v)
                    d=(a-sx*b)**2*L**2+Y**2
                    assert d>0
                    h=gcd(d,L**2)
                    key=(d//h,L**2//h)
                    q=L//gcd(L,Y)
                    assert key[1]==q*q
                    assert q//gcd(q,w)==v//gcd(v,w)
                    labels.add(key); row.add(key)
                    if i==t: paired.add(key)
                    g=gcd(g,d*(D//L)**2)
                    edges+=1; quotient_checks+=1
                pins.append(len(row))
            cases.append(dict(K=len(labels),paired=len(paired),minPin=min(pins),maxPin=max(pins),gcd=str(g)))
        results.append(dict(k=k,m=m,slopes=len(slopes),n=n,results=cases))
print(json.dumps(dict(edges=edges,quotientChecks=quotient_checks,cases=results),indent=2))
