#!/usr/bin/env python3
"""Exact metric-stress sign and rank certificate; not a whole-target proof."""
from fractions import Fraction as F
from math import isqrt
import json

b = [[0,0,1,-2,1],[0,-2,2,2,-2],[1,2,-6,2,1],
     [-2,2,2,-2,0],[1,-2,1,0,0]]
cells = [(i,j) for i in range(5) for j in range(5) if b[i][j]]
assert len(cells) == 19
def D(i,j): return 9+i+2*j
def w(i,j): return D(i,j)*b[i][j]

lines = [(f'A{i}', (9+i,2*i), 1, [(i,j) for j in range(5) if b[i][j]]) for i in range(5)]
lines += [(f'B{j}', (j,9+2*j), 1, [(i,j) for i in range(5) if b[i][j]]) for j in range(5)]
lines += [(f'E{k}', (9+k,9+2*k), -1,
           [(i,j) for i,j in cells if i+j==k]) for k in range(2,7)]
coeff = []
rows = [[F(0) for _ in range(30)] for _ in cells]
for l,(label,(nx,ny),eta,incident) in enumerate(lines):
    T=(-ny,nx); q=nx*nx+ny*ny
    def t(i,j): return F(-ny*i+nx*j,D(i,j)*q)
    assert sum(w(i,j) for i,j in incident)==0
    assert sum(w(i,j)*t(i,j) for i,j in incident)==0
    kappa=sum(w(i,j)*t(i,j)**2 for i,j in incident)
    independent=sum(F(b[i][j]*(i*i+j*j),D(i,j)*q) for i,j in incident)
    assert kappa==independent
    coeff.append((label,T,eta*kappa))
    for i,j in incident:
        row=rows[cells.index((i,j))]
        row[2*l]=F(eta)
        row[2*l+1]=eta*t(i,j)
assert all(sum(w(i,j)*rows[r][c] for r,(i,j) in enumerate(cells))==0 for c in range(30))
assert coeff[4][2]==F(2,3315)

def rank(a):
    a=[r[:] for r in a]
    n=0
    for j in range(len(a[0])):
        pivot=next((i for i in range(n,len(a)) if a[i][j]),None)
        if pivot is None: continue
        a[n],a[pivot]=a[pivot],a[n]
        x=a[n][j]
        a[n]=[v/x for v in a[n]]
        for i in range(n+1,len(a)):
            if a[i][j]:
                x=a[i][j]
                a[i]=[v-x*u for v,u in zip(a[i],a[n])]
        n+=1
        if n==len(a): break
    return n
assert rank(rows)==18

def rank_one(x):
    return sum(c*abs(x[0]*T[0]+x[1]*T[1])**3 for _,T,c in coeff)
assert rank_one((1,1)) == F(-9697,4157010)
assert rank_one((1,2)) == F(18063,646646)

def bracket(x,delta=F(1,10000),B=10**12):
    lower=upper=F(0)
    for _,T,c in coeff:
        q=F((x[0]*T[0]+x[1]*T[1])**2)+delta*(T[0]**2+T[1]**2)
        r=isqrt((q.numerator*B*B)//q.denominator)
        lo,hi=F(r,B),F(r+1,B)
        assert lo**2<=q<hi**2
        a,b=sorted((c*q*lo,c*q*hi))
        lower+=a
        upper+=b
    return lower,upper

minus=bracket((1,1)); plus=bracket((1,2))
assert F(-2332,10**6)<minus[0]<=minus[1]<F(-2331,10**6)
assert F(27933,10**6)<plus[0]<=plus[1]<F(27934,10**6)
print(json.dumps({
    "scope":"ordinary-math metric stress certificate, not official target checker",
    "rank":rank(rows), "core_cells":len(cells), "delta":"1/10000",
    "coefficients":{label:str(c) for label,_,c in coeff},
    "rank_one":{"minus":str(rank_one((1,1))),"plus":str(rank_one((1,2)))},
    "positive_definite_intervals":{"minus":[str(x) for x in minus],"plus":[str(x) for x in plus]}
},indent=2))
