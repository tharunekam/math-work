#!/usr/bin/env python3
"""Check simultaneous CRT extension and the complete mod-17 pencil."""
import json
import sys
from math import gcd, isqrt
from pathlib import Path

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)
here = Path(__file__).resolve().parent
joint = json.loads((here.parent / "combined-plus-four.json").read_text())
rows = json.loads((here / "pencil17.json").read_text())
M, X = int(joint["modulus"]), int(joint["root"])
assert pow(X,7,M) == int(joint["residue"])
T, q = 617760, 17

def extend(x, n, a, p):
    assert gcd(n,p) == 1 and 0 <= x < n and 0 <= a < p
    y = x+n*((a-x)*pow(n,-1,p)%p)
    assert y%n == x and y%p == a and 0<=y<n*p
    return y,n*p

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

for p,r in [(1481,308),(1777,1282)]:
    X,M=extend(X,M,r,p)
assert gcd((pow(X,7,M)*2*3**8+1)%M,M) == 1
histogram = [0]*(q+2)
hits = [0]*(q*q)
assert [r["s"] for r in rows] == list(range(q+1))
for row in rows:
    p,s,x,m,e = (row[k] for k in ("p","s","x","m","e"))
    assert prime(p) and pow(x,7,p)==m and (m*2*3**8+1)%p==0
    assert (q*T)%e==0 and pow(2,e,p)==pow(3,e,p)==1
    assert all(pow(2,e//d,p)!=1 or pow(3,e//d,p)!=1
               for d in range(2,e+1) if e%d==0 and prime(d))
    A,B=pow(2,T,p),pow(3,T,p)
    assert pow(A,q,p)==pow(B,q,p)==1
    if s<q:
        assert B!=1 and A==pow(B,s,p)
    else:
        assert A!=1 and B==1
    for u in range(q):
        for v in range(q):
            actual=(pow(A,u,p)*pow(B,v,p))%p==1
            assert actual == ((s*u+v)%q==0 if s<q else u==0)
            hits[q*u+v]+=actual
    X,M=extend(X,M,x,p)
for value in hits:
    histogram[value]+=1
assert histogram[1]==288 and histogram[18]==1
assert X**7>max(r["p"] for r in rows)
print(json.dumps(dict(base_period=T,full_period=T*q,coarse_index=T*T,
                      old_anchor_gcd=1,lifts_with_single_divisor=histogram[1],
                      lifts_with_18_divisors=histogram[18],
                      root_digits=len(str(X)),modulus_digits=len(str(M))),sort_keys=True))
