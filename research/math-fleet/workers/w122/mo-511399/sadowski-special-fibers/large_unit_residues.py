"""Compute the fundamental norm-one unit in a finite ring, in two CF coordinates."""
import subprocess,sys,json
from math import isqrt,prod,gcd
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from sympy import primerange
root=Path(__file__).resolve().parent
@lru_cache(maxsize=16)
def modulus(h,stop):
    primes=list(map(int,primerange(2,stop+1)))
    m=prod(primes)
    for p in primes:
        while h%p==0:m*=p;h//=p
    return m
def get(D,h,pd,stop,mode):
    m=modulus(h,stop)
    args=f'{D} {isqrt(D)} {pd} {mode} {m:x}'
    raw=subprocess.check_output([str(root/'modular_unit')],input=args,text=True,timeout=3000)
    e,f=map(lambda z:int(z,16),raw.split());assert (e*e-D*f*f-1)%m==0
    return m,e,f
if __name__=='__main__':
    from stream_unit import stream_unit
    for D in range(2,100):
        if isqrt(D)**2==D:continue
        e,f,p=stream_unit(D,1000);a=get(D,60,p,97,0);b=get(D,60,p,97,1)
        assert a==b and a[1:]==(e%a[0],f%a[0])
    print('Verified both coordinate choices below 100')
