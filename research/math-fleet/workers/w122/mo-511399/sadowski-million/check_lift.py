"""Independent check of every nonzero index-class exclusion in singleton-certificates.json."""
from functools import cache
import json
from math import isqrt,lcm
from pathlib import Path

ROOT=Path(__file__).resolve().parent
DATA=json.loads((ROOT/'singleton-certificates.json').read_text())
K=DATA['common_period']


@cache
def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


@cache
def stride(p,seed,j):
    assert prime(p) and p not in (2,3,11)
    s=(27 if seed==4 else 274)
    u0=(33*seed+23)%p
    u1=(1057*u0+6072*s)%p
    a,b=2,2114%p
    for _ in range(K):
        a,b=b,(2114*b-a)%p
    # a is the trace of the K-step unit. u is the homogeneous, shifted coefficient.
    for _ in range(j):u0,u1=u1,(2114*u1-u0)%p
    y,z=u0,u1
    for _ in range(K):y,z=z,(2114*z-y)%p
    return a,u0,y


for row in DATA['rows']:
    seed,x,j=row['seed'],row['x'],row['j0']
    t,s=seed,(27 if seed==4 else 274)
    for _ in range(j):t,s=1057*t+184*s+736,6072*t+1057*s+4232
    known=[t,4*t+1,(21*t+13-3*s)//2,(21*t+13+3*s)//2,
           (16*t**2+20*t+5)*(144*t**3+276*t**2+157*t+24)]
    assert len(set(known))==5 and min(known)>0 and known[row['known_section']]==x
    for mark in known:
        f=(1+mark)*(1+(12*t+7)*mark)*(1+(12*t**2+19*t+8)*mark)
        assert isqrt(f)**2==f
    mod=1
    for q,primes in row['singleton_certificates']:
        possible=set(range(q))
        for p in primes:
            trace,u0,u1=stride(p,seed,j)
            u,v=u0,u1
            keep=set()
            for n in range(q):
                if n in possible:
                    tau=(u-23)*pow(33,-1,p)%p
                    a,b,c=1,12*tau+7,12*tau*tau+19*tau+8
                    val=(1+x*a)*(1+x*b)*(1+x*c)%p
                    if val==0 or pow(val,(p-1)//2,p)==1:keep.add(n)
                u,v=v,(trace*v-u)%p
            assert (u,v)==(u0,u1)
            possible=keep
        assert possible=={0}
        mod=lcm(mod,q)
    assert mod==row['rest_modulus'] and K*mod==row['necessary_index_modulus']
    print(f'seed={seed} x={x} j0={j} section={row["known_section"]} index-modulus-digits={len(str(K*mod))}')

assert len(DATA['rows'])==15
minimum=min(r['necessary_index_modulus'] for r in DATA['rows'])
assert minimum>10**210
print(f'All fifteen singleton congruences verified. Minimum modulus {minimum}.')
