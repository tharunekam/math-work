"""Exact signed matrix and small-polynomial replay, Python 3 and SymPy."""
from pathlib import Path
import json
from collections import deque
from math import gcd, prod
from sympy import Poly, Symbol, factor_list

root=Path(__file__).resolve().parent
z=Symbol('z')
def move(u,j,n):
    a,b,c,d=u
    return ((b,-a%n,d,-c%n),(-b%n,a,-d%n,c),(a,(a+b)%n,c,(c+d)%n),(a,(b-a)%n,c,(d-c)%n))[j]

def word(q):
    return ([2] if q>=0 else [3])*abs(q)

def value(w,n):
    x=(1,0,0,1)
    for s in w: x=move(x,s,n)
    return x

def order(n):
    primes=[p for p in range(2,n+1) if n%p==0 and all(p%d for d in range(2,int(p**0.5)+1))]
    return n**3*prod(p*p-1 for p in primes)//prod(p*p for p in primes)

def layers(n):
    one=(1,0,0,1)
    seen={one}; frontier=[one]; counts=[]
    while frontier:
        counts.append(len(frontier)); nxt=[]
        for u in frontier:
            for j in range(4):
                v=move(u,j,n)
                if v not in seen:seen.add(v);nxt.append(v)
        frontier=nxt
    assert sum(counts)==order(n)
    return counts

small=json.loads((root/'even-small-spheres.json').read_text())
assert [n for n,g in small]==list(range(2,54,2))
for n,g in small:
    assert layers(n)==g
    f=Poly.from_list(g[::-1],gens=z)
    scalar,fac=factor_list(f)
    assert scalar*prod(t**e for t,e in fac)==f
    monic=[(t,e) for t,e in fac if t.LC()==1]
    want=[(Poly(z+1,z),2 if n in (4,8) else 1)]
    if n==2:want.append((Poly(z*z+z+1,z),1))
    assert monic==want

rows=json.loads((root/'even-antipode-words.json').read_text())
assert [row[0] for row in rows]==list(range(54,1200,2))
for row in rows:
    n=row[0]; k=n//2
    if len(row)==2:
        w=list(map(int,row[1])); target=(n-1,k,0,n-1)
    else:
        _,p,qs,x,r=row
        h=[]
        for u in qs:h+=word(u)+[1]
        a,b,c,d=value(h,n)
        assert c==0 and a in (p%n,-p%n) and gcd(p,n)==1
        w=h+word(x)+[j^1 for j in reversed(h)]+word(r)
        target=(1,k,0,1)
    assert len(w)<=k and (0 in w or 1 in w) and value(w,n)==target
print('26 full signed BFS tables and exact Z-polynomial factorizations; 573 antipodal rotation-word certificates.')
