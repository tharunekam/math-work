"""Verify positional moments using integer arithmetic and explicit cyclic rulers."""
from itertools import combinations
from fractions import Fraction
from math import sqrt
import json


def singer(p,c):
    m=p*p+p+1
    x,y,z=1,0,0
    points=[]
    for i in range(m):
        if z==0: points.append(i)
        x,y,z=c*z%p,(x+z)%p,y
    if len(points)!=p+1: return None
    D={y-x for x,y in combinations(points,2)}
    if len(D)*2!=m-1 or any(m-d in D for d in D):return None
    return points


def sigma2(A,step):
    k=len(A)
    y=[a-step*i for i,a in enumerate(A)]
    mu=sum(y)/k
    return sum((v-mu)**2 for v in y)/k


examples=[]
for p in (3,5,7,11,19,41,101,983,1193):
    k=p+1;m=k*(k-1)+1
    points=singer(p,4) if p==1193 else next((A for c in range(1,p) if (A:=singer(p,c)) is not None),None)
    if points is None:continue
    selected=0
    for i,a in enumerate(points):
        gap=(a-points[i-1])%m
        if gap*4<k or gap>4*k:continue
        A=sorted((x-a)%m for x in points)
        periodic=sigma2(A,Fraction(m,k))
        assert periodic==Fraction(m*(k-1)**3,12*k*k)
        chord=sigma2(A,Fraction(m-gap,k-1))
        selected+=1
        if selected==1:
            examples.append(dict(k=k,gap=gap,chord_rms_over_k32=sqrt(float(chord))/k**1.5))
        if p>=100:break
print(json.dumps(examples,indent=2))
