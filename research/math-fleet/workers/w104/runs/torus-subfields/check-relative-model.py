"""Evaluate the fixed-order split equations against direct powers in small fields."""
from math import gcd
from random import Random
from pathlib import Path
import sys
fields=Path(__file__).resolve().parents[1]/'high-weight'/'slope-five'
sys.path.insert(0,str(fields))
from slope5 import Field

def power(K,x,e):
    v=1
    while e:
        if e&1:v=K.mul(v,x)
        x=K.sq(x)
        e>>=1
    return v

def split_value(K,x,p,h,t):
    # Each coordinate is a different embedding over GF(2^t).
    xs=[x]
    for _ in range(2*p-1):
        v=xs[-1]
        for _ in range(t):v=K.sq(v)
        xs.append(v)
    assert power(K,xs[-1],1<<t)==x
    if x==0:return [0]*(2*p)
    return [K.mul(xs[(i+p+h)%(2*p)],K.inv(K.mul(xs[(i+h)%(2*p)],K.mul(xs[i],xs[(i+p)%(2*p)])))) for i in range(2*p)]

cases=checks=0
for p in (3,4,5):
    for t in range(1,5):
        m=p*t;q=1<<m
        K=Field(2*m)
        for h in range(1,p):
            s=1<<(h*t)
            e=((s-1)*q-(s+1))%(q*q-1)
            assert gcd(e,q*q-1)==1 and e%(q-1)==(-2)%(q-1) and e%(q+1)==(-2*s)%(q+1)
            rng=Random(4242+m*101+h)
            for x in [0,1]+[rng.randrange(K.q) for _ in range(12)]:
                fx=split_value(K,x,p,h,t)
                f1=split_value(K,x^1,p,h,t)
                v=power(K,x,e)^power(K,x^1,e)
                for a,b in zip(fx,f1):
                    assert a^b==v
                    for _ in range(t):v=K.sq(v)
                    checks+=1
            cases+=1
print(f'{cases} triples (p,h,t), {checks} embedded derivative values verified; t includes divisors of 2p.')
