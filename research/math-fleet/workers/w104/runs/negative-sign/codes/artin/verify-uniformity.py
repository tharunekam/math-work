"""Independently replay the exhaustive small fields and the six-input witnesses."""
from pathlib import Path
import json
rows=json.loads(Path(__file__).with_name("uniformity.json").read_text())
def polymod(x,p):
    while x.bit_length()>=p.bit_length():
        x ^= p<<(x.bit_length()-p.bit_length())
    return x
def mul(x,y,p):
    z=0
    while y:
        if y&1: z^=x
        y>>=1
        x<<=1
    return polymod(z,p)
def power(x,k,p):
    value=1
    while k:
        if k&1: value=mul(value,x,p)
        k>>=1
        x=mul(x,x,p)
    return value
def gcd(a,b):
    while b: a,b=b,polymod(a,b)
    return a
def irreducible(p,m):
    x=polymod(2,p)
    y=x
    for i in range(1,m+1):
        y=mul(y,y,p)
        if i<=m//2 and gcd(p,y^x)!=1: return False
    return y==x
assert [r["m"] for r in rows]==[m for m in range(1,30) if m%3]
for row in rows:
    m,p,d,y=[row[k] for k in ("m","modulus","d","y")]
    q=1<<m
    assert p.bit_length()==m+1 and irreducible(p,m)
    assert (7*d-3)%(q-1)==0 and d>0
    roots=row["roots"]
    D=lambda x: power(x,d,p)^power(x^1,d,p)
    assert len(roots)==len(set(roots)) and all(0<=x<q and D(x)==y for x in roots)
    if "exact" in row:
        counts=[0]*q
        for x in range(0,q,2):
            counts[D(x)]+=2
        assert max(counts)==row["exact"]==len(roots)
    else:
        assert len(roots)>=6
assert ((1<<29)<25*18**6<(1<<30))
print("PASS: all 20 eligible fields below 30, exhaustive through 14, six inputs in every larger row")
