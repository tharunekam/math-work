"""Independent binary-polynomial replay of the slope-four certificates and bounds."""
import csv
from pathlib import Path
from math import gcd
import json

here=Path(__file__).resolve().parent

def remainder(x,p):
    while x.bit_length()>=p.bit_length():
        x^=p<<(x.bit_length()-p.bit_length())
    return x

def polynomial_gcd(x,y):
    while y:
        x,y=y,remainder(x,y)
    return x

def checked_field(m,poly,eta):
    q=1<<m
    def mul(a,b):
        z=0
        while b:
            if b&1:z^=a
            b>>=1
            a<<=1
            if a&q:a^=poly
        return z
    assert poly.bit_length()==m+1 and poly&1 and 0<eta<q
    x=2;trace=0;y=eta
    for j in range(1,m+1):
        x=mul(x,x)
        if j<=m//2:assert polynomial_gcd(x^2,poly)==1
        trace^=y;y=mul(y,y)
    assert x==2 and trace==1
    def prod(a,b):
        u,v=a&(q-1),a>>m
        s,t=b&(q-1),b>>m
        vt=mul(v,t)
        return (mul(u,s)^mul(eta,vt)) | ((mul(v,s)^mul(u,t)^vt)<<m)
    def power(x,d):
        y=1
        while d:
            if d&1:y=prod(y,x)
            x=prod(x,x);d>>=1
        return y
    return power

rows=list(csv.DictReader((here/'witnesses.csv').open()))
degrees=set()
for row in rows:
    m,p,eta,b,x,y,z=map(int,(row[k] for k in ('m','poly','eta','output','x0','x1','x2')))
    q=1<<m
    assert m not in degrees and q<=b<q*q
    degrees.add(m)
    power=checked_field(m,p,eta)
    roots={w^k for w in (x,y,z) for k in (0,1)}
    assert len(roots)==6 and all(0<=w<q*q for w in roots)
    for w in roots:assert power(w,3*q-5)^power(w^1,3*q-5)==b
    if m in (43,86):
        assert b>>m==1 and len({x>>m,y>>m,z>>m})==3
        assert all(w>>m for w in (x,y,z))
data=json.loads((here/'resultant.json').read_text())
assert (data['a'],data['slope'],data['degree_in_t'],data['removed_t_power'])==(3,4,41,9)
assert {43,86}<=degrees and all(43%i for i in range(2,7))
D=11**6
assert (1<<84)>(D**2+8)**2 and (1<<83)<(D**2+8)**2
for m in range(4,84):
    assert m%4==0 or any(m%d==0 and (m//d)%2 for d in degrees),m
for m,poly,eta in [(2,7,2),(3,11,1)]:
    q=1<<m;delta={}
    power=checked_field(m,poly,eta)
    for x in range(q*q):
        b=power(x,3*q-5)^power(x^1,3*q-5)
        delta[b]=delta.get(b,0)+1
    assert max(delta.values())==4
print(f'{len(rows)} independent six-input certificates; two smooth degree-43 descent anchors; every smaller half-degree from m=4 covered; m=2,3 both exactly four.')
