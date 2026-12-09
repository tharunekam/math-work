"""Exact 12-prime cover certificate for restricted odd-target Fibonacci multipliers."""
from math import gcd,isqrt,prod
from collections import Counter
import json
T=720
R={3:2,7:1,11:1,17:15,19:2,23:15,31:2,41:8,61:22,107:99,2521:2513,103681:576}
V={}
for p,r in R.items():
    assert all(p%d for d in range(2,isqrt(p)+1)) and 0<r<p
    a,b=0,1;v=[]
    while True:
        v.append(a);a,b=b,(a+b)%p
        if (a,b)==(0,1):break
    assert T%len(v)==0;V[p]=v
I=sorted({m*u%T for m in (3,6) for u in range(T) if gcd(u,T)==1})
def hits(t):return sum(v[t%len(v)]==R[p] for p,v in V.items())
H=Counter(map(hits,I));assert H=={3:72,4:24}
# Independent fast doubling, both multipliers and every unit class.
def f(n,p):
    if not n:return 0,1
    a,b=f(n//2,p);c=a*(2*b-a)%p;d=(a*a+b*b)%p
    return (d,(c+d)%p) if n%2 else (c,d)
for p in R:
    assert f(T,p)==(0,1)
    assert all(f(t,p)[0]==V[p][t%len(V[p])] for t in range(T))
for m in (3,6):
    for u in range(T):
        if gcd(u,T)==1:assert sum(f(m*u,p)[0]==r for p,r in R.items())>=3
M=2*prod(R);a=1
for p,r in R.items():
    z=M//p;a+=z*((r-a)*pow(z,-1,p)%p)
a%=M
assert a%2 and all(a%p==r for p,r in R.items())
# Actual parity-compatible indices need not have the special form.
escapes=[t for t in range(0,T,3) if hits(t)<3]
assert escapes and not set(escapes)&set(I)
print(json.dumps(dict(period=T,modulus=M,residue=a,prime_residues=R,exact_periods={p:len(v) for p,v in V.items()},restricted_indices=len(I),restricted_hit_histogram=dict(sorted(H.items())),all_parity_compatible_histogram=dict(sorted(Counter(hits(t) for t in range(0,T,3)).items())),escape_count=len(escapes),first_positive_escape=next(t for t in escapes if t>0),scope='restricted multipliers only',root_proved=False),indent=2))
