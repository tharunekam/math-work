"""Check each finite Gaussian factorization fiber against unit orbits."""
import json
from functools import lru_cache
from math import gcd,isqrt

@lru_cache(maxsize=None)
def fiber(n):
    out=set()
    for x in range(-isqrt(n),isqrt(n)+1):
        y=isqrt(n-x*x)
        if y*y==n-x*x: out.update(((x,y),(x,-y)))
    return out

def mul(p,q):
    x,y=p;z,t=q
    return x*z-y*t,x*t+y*z

units=fiber(1);assert len(units)==4
pairs=0;values=0;empty=0;factorizations=0
for a in range(129):
    for b in range(129):
        if gcd(a,b)!=1: continue
        pairs+=1
        actual={w:set() for w in fiber(a*b)}
        for x in fiber(a):
            for y in fiber(b): actual[mul(x,y)].add((x,y))
        if not actual: empty+=1
        for w,parts in actual.items():
            assert len(parts)==4
            x,y=next(iter(parts))
            assert parts=={(mul(x,u),mul(y,(u[0],-u[1]))) for u in units}
            values+=1;factorizations+=len(parts)
print(json.dumps(dict(maximum_norm=128,coprime_pairs=pairs,empty_product_fibers=empty,
    checked_Gaussian_integers=values,checked_factorizations=factorizations,
    includes_zero_ends=True),indent=2))
