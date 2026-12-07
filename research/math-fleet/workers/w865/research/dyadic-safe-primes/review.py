"""Independent finite test of the triangular-capacity classification."""
from math import isqrt
import json

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def capacity(m):
    best=m
    for d in range(1,isqrt(m)+1):
        if m%d: continue
        for o in {d,m//d}:
            if o%2: best=min(best,m//o+(o-1)//2)
    return best

checked=0
for a in range(12,19):
    n=1<<a
    for p in range(n+1,8*n,2):
        # The order classification applies to any even M with large capacity.
        m=p-1
        if capacity(m)<n: continue
        odd=m//(m&-m)
        assert odd in (1,3,5,7) or (prime(odd) and m//odd in (2,4)), (a,p)
        if m//odd==4 and odd>7:
            assert 8*n-27<=p<8*n and p%8==5 and 8*n-p in (3,11,19,27)
        checked+=1
print(json.dumps(dict(dyadic_exponents=[12,18],surviving_integer_orders=checked,
                     root_verdict=None)))
