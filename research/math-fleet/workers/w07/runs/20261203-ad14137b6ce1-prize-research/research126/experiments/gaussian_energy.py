"""Exact primitive heights and normalized additive/multiplicative energies."""
from gaussian_cube import Z,gen
from math import gcd
from collections import Counter
import json
for d in range(3,12):
    A=sorted(abs(gen(Z[:d],e)[0]) for e in range(1<<(d-1)))
    n=len(A)
    assert len(set(A))==n
    plus=Counter();times=Counter();height=0
    for j,a in enumerate(A):
        plus[2*a]+=1;times[a*a]+=1
        for b in A[:j]:
            plus[a+b]+=2;times[a*b]+=2
            height=max(height,(a+b)//gcd(a,b))
    print(json.dumps(dict(d=d,n=n,H=height,sumset=len(plus),productset=len(times),additiveEnergy=sum(v*v for v in plus.values()),multiplicativeEnergy=sum(v*v for v in times.values()))),flush=True)
