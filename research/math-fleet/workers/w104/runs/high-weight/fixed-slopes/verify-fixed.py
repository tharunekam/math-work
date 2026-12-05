"""Independent full-field certificate, threshold and symbolic-degree verifier."""
import csv
import json
from pathlib import Path

root=Path(__file__).resolve().parent
data=list(csv.DictReader((root/'fixed-witnesses.csv').open()))
results=list(map(json.loads,(root/'resultants.jsonl').open()))
assert [r["a"] for r in results]==list(range(1,7))
for r in results:
    a=r["a"]
    assert r["removed_t_power"]==a*a and r["degree_in_t"]==a*a+4*a+2


def polynomial_mod(a,b):
    while a.bit_length()>=b.bit_length():
        a ^= b<<(a.bit_length()-b.bit_length())
    return a


def gcd(a,b):
    while b:a,b=b,polynomial_mod(a,b)
    return a


def check(row,anchor):
    a,p,poly,b=[int(row[k]) for k in ("a","p","modulus","output")]
    roots=[int(row[k]) for k in ("x0","x1","x2")]
    q=1<<p
    def mult(u,v):
        w=0
        while v:
            if v&1:w^=u
            v>>=1;u<<=1
            if u&q:u^=poly
        return w
    z=2
    for i in range(1,p+1):
        z=mult(z,z)
        if i<=p//2:assert gcd(poly,z^2)==1
    assert z==2 and poly.bit_length()==p+1 and p%2
    def product(x,y):
        u,v=x%q,x//q
        s,t=y%q,y//q
        vt=mult(v,t)
        return (mult(u,s)^vt)|((mult(u,t)^mult(v,s)^vt)<<p)
    def power(x,e):
        y=1
        while e:
            if e&1:y=product(x,y)
            x=product(x,x);e>>=1
        return y
    six={x^e for x in roots for e in (0,1)}
    assert len(six)==6 and all(0<=x<q*q for x in six) and q<=b<q*q
    for x in six:assert power(x,a*q-a-1)^power(x^1,a*q-a-1)==b
    if anchor:
        assert b//q==1 and len({x//q for x in roots})==3
        assert all(x//q for x in roots)
        A=a-a%2
        for x in roots:
            y=power(x,q)
            assert product(power(y,A),power(x^1,A+2))!=product(power(y^1,A),power(x,A+2))


for a,anchor,threshold in [(5,53,89),(6,67,95)]:
    rows=[r for r in data if int(r['a'])==a]
    ms=[int(r['p']) for r in rows]
    assert len(ms)==len(set(ms)) and anchor in ms
    assert all(anchor%i for i in range(2,int(anchor**0.5)+1)) and anchor>a*a+4*a+2
    assert threshold==next(m for m in range(3,151,2) if 2**m>=((2*a+3)**12+8)**2)
    for row in rows:check(row,int(row['p'])==anchor)
    missing=[m for m in range(5,threshold,2) if not any(m%s==0 for s in ms)]
    assert not missing,missing
    print(f"a={a}, slope={2*a+1}, {len(rows)} verified six-input certificates, smooth anchor {anchor}, all odd m below {threshold} covered")
