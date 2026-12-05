"""Exhaust the first positive distinct Vieta triples at fixed integral inputs."""
from functools import lru_cache
from math import isqrt
from pathlib import Path
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'polyfour'))
from middle_cf import solutions
from all_classes import primes


def scan(x, bound):
    support=set(primes(x+1)) | set(primes(x*x+3*x+1))
    ds=[1]
    for p in sorted(support):
        if x%p==0: continue
        if p==2 or pow(-x, (p-1)//2, p)==1:
            ds += [d*p for d in ds]
    m = 8 if x%8==0 else 4 if x%4==0 else 2 if x%2==0 else 1
    pairs={};raw=0;classes=0
    for d in ds:
        if d%m!=1%m or any(p!=2 and pow(d,(p-1)//2,p)!=1 for p in primes(x)):continue
        classes+=1
        rows=solutions(d*x,d,bound-1);raw+=len(rows)
        for y,z in rows:
            if y%d or z<2:continue
            t=z+1;u=y//d
            assert 1+x*z*z==d*u*u
            v=(1+x)*d*(1+t*x);r=isqrt(v)
            if r*r==v:
                pairs[t]=r*u
                assert (r*u)**2==(1+x)*(1+t*x)*(1+(t-1)**2*x)
    if x+3<=bound:assert x+3 in pairs
    if x<=512:
        def q(t):return (1+x)*(1+t*x)*(1+(t-1)**2*x)
        oracle={t for t in range(3,301) if isqrt(q(t))**2==q(t)}
        assert oracle=={t for t in pairs if t<=300}
    return [x,classes,raw,sorted(pairs.items())]

if __name__=='__main__':
    lo,hi,e=map(int,sys.argv[1:]);bound=10**e
    for x in range(lo,hi+1):print(json.dumps(scan(x,bound),separators=(',',':')),flush=True)
