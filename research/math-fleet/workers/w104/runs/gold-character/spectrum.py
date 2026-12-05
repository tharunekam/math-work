"""Compute complete derivative spectra at increment one by direct powers of every field input."""
from array import array
from math import gcd
from check import Field
import json

for n in (10,14,18):
    F=Field(n)
    for s in range(2,n//2,2):
        if gcd(s,n)!=2:
            continue
        for t in (1,2):
            d=(1<<s)+1+t*(F.N//3)
            if gcd(d,F.N)!=1:
                continue
            count=bytearray(F.q)
            for x in range(0,F.q,2):
                b=F.power(x,d)^F.power(x^1,d)
                count[b]+=2
            spectrum={i:count.count(i) for i in set(count)}
            assert sum(spectrum.values())==F.q and sum(i*k for i,k in spectrum.items())==F.q
            assert max(spectrum)<=10
            print(json.dumps(dict(n=n,s=s,t=t,exponent=d,modulus=F.modulus,spectrum=spectrum)),flush=True)
