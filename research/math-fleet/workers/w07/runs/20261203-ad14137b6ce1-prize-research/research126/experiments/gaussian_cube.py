"""Gaussian conjugation cube; exact supports, validated by direct integer sums."""
from itertools import combinations,product
from math import prod
from functools import lru_cache
from sympy import factorint,isprime
import json
@lru_cache(None)
def factors(n):
    if not n: raise ValueError("zero factor")
    fac=factorint(abs(n));assert all(isprime(p) for p in fac) and prod(p**e for p,e in fac.items())==abs(n)
    return frozenset(int(x) for x in fac)
Z=((2,1),(3,2),(4,1),(5,2),(6,1),(5,4),(7,2),(6,5),(8,3),(8,5),(9,4),(10,1))
def gmul(z,w):
    a,b=z;c,d=w
    return a*c-b*d,a*d+b*c
def gen(z,e):
    v=(1,0)
    for j,(a,b) in enumerate(z):
        v=gmul(v,(a,b if e>>j&1 else -b))
    return v
def run(d):
    z=Z[:d]
    assert len({a*a+b*b for a,b in z})==d and all(isprime(a*a+b*b) for a,b in z)
    traces={e:gen(z,e)[0] for e in range(1<<(d-1))}
    assert len(set(map(abs,traces.values())))==len(traces)
    index=sorted(traces)
    # Absolute traces retain the difference-factor identity when signs differ.
    partial={}
    for digits in product((-1,0,1),repeat=d):
        a=(1,0)
        for (r,s),t in zip(z,digits):
            if t:a=gmul(a,(r,s*t))
        partial[digits]=a
    ps=set(); used=[set(),set()]
    for e,f in combinations(index,2):
        es=tuple(1 if e>>j&1 else -1 for j in range(d))
        fs=tuple(1 if f>>j&1 else -1 for j in range(d))
        wsp=partial[tuple(x if x==y else 0 for x,y in zip(es,fs))]
        usp=partial[tuple(x if x!=y else 0 for x,y in zip(es,fs))]
        coord=int(traces[e]*traces[f]<0)
        a,b=wsp[coord],usp[coord]
        pair=abs(traces[e])+abs(traces[f])
        assert pair==2*abs(a*b)
        used[coord].update([abs(a),abs(b)])
        ps.update(factors(a));ps.update(factors(b));ps.add(2)
    if d<=8:
        assert ps==set().union(*(factors(abs(traces[e])+abs(traces[f])) for e,f in combinations(index,2)))
    print(json.dumps(dict(d=d,n=len(index),norm=prod(a*a+b*b for a,b in z),maximum=max(map(abs,traces.values())),support=len(ps),maxPrime=max(ps),distinctPartialReal=len(used[0]),distinctPartialImag=len(used[1]),distinctPartialCombined=len(used[0]|used[1]))),flush=True)
if __name__=="__main__":
    for d in range(3,11): run(d)
