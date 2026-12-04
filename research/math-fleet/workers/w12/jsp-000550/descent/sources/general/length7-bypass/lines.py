"""All rational lines supported on the 49 product-zero nodes, with multiplicities."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, lcm, comb
from pathlib import Path
import json
N=range(-3,4); grid=[(x,y) for x in N for y in N]
F=[0,-36,0,49,0,-14,0,1]
def derivative(x):return sum(k*f*x**(k-1) for k,f in enumerate(F) if k)
def normal(A,B,C):
    g=gcd(A,B,C)
    if A<0 or (A==0 and B<0):g=-g
    return (A//g,B//g,C//g)
def divide(poly,x):
    q=[0]*(len(poly)-1)
    for i in range(len(poly)-1,0,-1):q[i-1]=poly[i]+(x*q[i] if i<len(q) else 0)
    return q,poly[0]+x*q[0]
def kernel(vectors):
    piv={};dep=[]
    for i,v in enumerate(vectors):
        w=1<<i
        while v:
            k=v.bit_length()-1
            if k not in piv:break
            a,b=piv[k];v^=a;w^=b
        if v:piv[k]=(v,w)
        else:dep.append([j for j in range(len(vectors)) if w>>j&1])
    return dep
base={normal(d-y,x-c,c*y-d*x) for (x,y),(c,d) in combinations(grid,2)}
rs=[(a,b) for a in range(1,8) for b in range(a+1,61) if 60%(a*b)==0 and gcd(a,b)==1]
def row(a,b):
    lines=base|{normal(-b*derivative(x),a*derivative(y),b*x*derivative(x)-a*y*derivative(y)) for x,y in grid}
    data=[]
    for A,B,C in sorted(lines):
        if not B:
            pts=[int(A*x+C==0) for x,y in grid]
        else:
            poly=[sum(a*F[j]*comb(j,i)*(-A)**i*(-C)**(j-i)*B**(7-j) for j in range(i,8))-b*B**7*F[i] for i in range(8)]
            assert poly[-1]!=0
            pts=[]
            for x,y in grid:
                e=0
                if A*x+B*y+C==0:
                    while len(poly)>1:
                        q,r=divide(poly,x)
                        if r:break
                        poly=q;e+=1
                pts.append(e)
        if sum(pts)!=7:continue
        data.append([A,B,C,sum((z%2)<<j for j,z in enumerate(pts))])
    dep=kernel([v[-1] for v in data])
    return dict(a=a,b=b,lines=data,kernel=dep)
print(json.dumps([row(a,b) for a,b in rs],indent=1))
