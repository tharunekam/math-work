"""Validate the small-level integral factorization using integer and finite-field arithmetic."""
from pathlib import Path
from math import isqrt
import json
base=Path(__file__).resolve().parent
def trim(a):
    while a and a[-1]==0:a.pop()
    return a
def mul(a,b,p=0):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return trim([x%p for x in c] if p else c)
def rem(a,b,p):
    a=trim([x%p for x in a])
    while len(a)>=len(b):
        s=len(a)-len(b);c=a[-1]*pow(b[-1],-1,p)%p
        for j,x in enumerate(b):a[s+j]=(a[s+j]-c*x)%p
        trim(a)
    return a
def gcd(a,b,p):
    while b:a,b=b,rem(a,b,p)
    return a
def power_mod(a,k,h,p):
    result=[1]
    while k:
        if k%2:result=rem(mul(result,a,p),h,p)
        a=rem(mul(a,a,p),h,p);k//=2
    return result
def irreducible(f,p):
    assert p>=2 and all(p%i for i in range(2,isqrt(p)+1))
    h=[x%p for x in f];assert h[-1]!=0
    x=[0,1];w=x
    n=len(h)-1
    for i in range(1,n+1):
        w=power_mod(w,p,h,p)
        if i<=n//2:
            v=w+[0]*max(0,2-len(w));v[1]=(v[1]-1)%p
            if len(gcd(h,trim(v),p))!=1:return False
    return w==x

tables=dict(json.loads((base/'even-small-spheres.json').read_text()))
certs=json.loads((base/'modular-factors.json').read_text())
assert [n for n,_,_ in certs]==list(range(2,54,2))
for n,c,fs in certs:
    product=[c];monic=[]
    for f,e,p in fs:
        assert len(f)>=2 and f[-1]>0 and abs(f[0])==1 and e>=1
        if len(f)>2:assert irreducible(f,p)
        for _ in range(e):product=mul(product,f)
        if f[-1]==1:monic.append([f,e])
    assert product==tables[n]
    expected=[[[1,1],2 if n in (4,8) else 1]]
    if n==2:expected.append([[1,1,1],1])
    assert monic==expected
print('26 complete exact integer factorizations independently verified')
