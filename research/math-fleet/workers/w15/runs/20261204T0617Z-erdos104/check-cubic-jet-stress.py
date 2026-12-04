"""Verify the fixed rational stress, rank minor and interval sign. Standard library only."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import isqrt,comb
from pathlib import Path
import json

p=Path(__file__).resolve().parent
z=json.loads((p/'cubic-jet-stress.json').read_text())
k=z['k'];items=z['edges_with_nonzero_weight'];jvals=range(-k,k+1)
assert [tuple(e) for e,_ in items]==[e for e in combinations(jvals,3) if sum(e)==0]
h=defaultdict(int);b=defaultdict(int);d=defaultdict(int);rows=[]
for (x,y,w),weight in items:
    m=x*x+x*y+y*y; row={x:y-w,y:w-x,w:x-y}
    rows.append([row.get(t,0) for t in jvals])
    for t,v in row.items():
        h[t]+=weight*v;b[t]+=weight*m*v;d[t]+=weight*m*m*v
assert not any(h.values()) and not any(b.values())
assert [d[t] for t in jvals]==[-120*(-1)**i*comb(10,i) for i in range(11)]
# A rational rank >=8 certificate for the 13-by-11 first-order system.
a=[[Fraction(v) for v in row[:8]] for row in rows[:8]];det=Fraction(1)
for i in range(8):
    j=next(j for j in range(i,8) if a[j][i])
    if i!=j:a[j],a[i]=a[i],a[j];det=-det
    pivot=a[i][i];det*=pivot
    for j in range(i+1,8):
        ratio=a[j][i]/pivot
        for v in range(i,8):a[j][v]-=ratio*a[i][v]
assert det==-345600
rad=defaultdict(int)
for t in jvals:
    u=k*k+t*t; r=max(i for i in range(1,isqrt(u)+1) if u%(i*i)==0)
    rad[u//(r*r)]+=d[t]*u*r
assert {str(i):v for i,v in rad.items() if v}==z['nonzero_sqrt_coefficients']
scale=10**6;lower=Fraction(0);upper=Fraction(0)
for q,c in rad.items():
    floor=isqrt(q*scale*scale);ceil=floor if floor*floor==q*scale*scale else floor+1
    lo,hi=Fraction(floor,scale),Fraction(ceil,scale)
    lower+=c*(lo if c>0 else hi);upper+=c*(hi if c>0 else lo)
assert 0<lower<upper
print('13 rows: H and m B coefficients cancel for all 11 vertices.')
print('D coefficients:',[d[t] for t in jvals])
print('8-by-8 first-order minor:',det)
print('Radical sum lies in rational interval:',lower,upper)
print('10th moment:',sum(c*t**10 for t,c in d.items()))
