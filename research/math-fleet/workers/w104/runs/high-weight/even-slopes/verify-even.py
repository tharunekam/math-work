"""Pure polynomial replay, smoothness, subfield and 2-adic coverage for the even packet."""
from math import gcd
from pathlib import Path
import csv
root=Path(__file__).resolve().parent

def rem(a,b):
    while a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
    return a

def pgcd(a,b):
    while b:a,b=b,rem(a,b)
    return a

class Field:
    def __init__(self,m,poly,eta):
        self.m,self.poly,self.eta=m,poly,eta;self.q=1<<m
        p=2
        for j in range(1,m+1):
            p=self.mul(p,p)
            if j<=m//2:assert pgcd(p^2,poly)==1
        assert p==2 and poly.bit_length()==m+1 and self.trace(eta)==1
    def mul(self,x,y):
        a=0
        while y:
            if y&1:a^=x
            y>>=1;x<<=1
            if x&self.q:x^=self.poly
        return a
    def trace(self,x):
        t=0
        for _ in range(self.m):t^=x;x=self.mul(x,x)
        return t
    def prod(self,x,y):
        q=self.q
        a,b=x%q,x//q;c,d=y%q,y//q
        bd=self.mul(b,d)
        return (self.mul(a,c)^self.mul(self.eta,bd))|((self.mul(a,d)^self.mul(b,c)^bd)*q)
    def power(self,x,d):
        y=1
        while d:
            if d&1:y=self.prod(y,x)
            x=self.prod(x,x);d>>=1
        return y
    def roots_as(self,y):
        basis={}
        for i in range(self.m):
            a=1<<i;c=self.mul(a,a)^a
            while c and c.bit_length() in basis:
                z,t=basis[c.bit_length()];c^=z;a^=t
            if c:basis[c.bit_length()]=c,a
        a=0
        while y:
            if y.bit_length() not in basis:return None
            z,t=basis[y.bit_length()];y^=z;a^=t
        return a

def check(row,anchor):
    a,m,poly,eta,b=map(int,[row[c] for c in ('a','p','poly','eta','output')])
    K=Field(m,poly,eta);q=K.q
    roots=[int(row[k])for k in ('x0','x1','x2')]
    pts={x^e for x in roots for e in [0,1]}
    assert len(pts)==6 and 0<=min(pts) and max(pts)<q*q and 0<=b<q*q
    for x in pts:assert K.power(x,a*q-a-1)^K.power(x^1,a*q-a-1)==b
    if anchor:
        assert b//q==1 and len({x//q for x in roots})==3 and all(x//q for x in roots)
        aa=a-a%2
        for x in roots:
            y=K.power(x,q)
            assert K.prod(K.power(y,aa),K.power(x^1,aa+2))!=K.prod(K.power(y^1,aa),K.power(x,aa+2))
    if a==5 and m==106:
        xi=K.roots_as(1)
        assert xi not in (None,0,1) and K.mul(xi,xi)^xi==1 and K.trace(xi)==1
        shift=K.roots_as(eta^xi)
        assert shift is not None and K.mul(shift,shift)^shift==eta^xi
    return a,m

if __name__ == "__main__":
    rows=list(csv.DictReader((root/'even-witnesses.csv').open()))
    expected={3:32,5:64,6:64}
    cases={}
    for row in rows:
        a,m=int(row['a']),int(row['p'])
        check(row,m==expected[a] or (a==5 and m==106))
        cases.setdefault(a,set()).add(m)
    for a,M in expected.items():
        N=a*a+4*a+2;B=2*a+3
        assert M==1<<((2*N).bit_length()-1) and M in cases[a]
        cutoff=next(m for m in range(2,200,2) if 2**m>=(B**12+8)**2)
        for s in (2,4,8,16,32):
            if s>=M or (a==5 and s==2):continue
            assert s in cases[a]
        for m in range(2,cutoff,2):
            if m==2 and a==5:continue
            assert any(m%d==0 and m//d%2 for d in cases[a]),(a,m)
        print(f"a={a}: {len(cases[a])} verified finite witnesses, dyadic anchor {M}, first even Hasse-Weil degree {cutoff}")
    assert 53>47 and 106 in cases[5]
    # The exception in GF(16) uses exponent 14, in the inverse orbit.
    K=Field(2,7,2);d=5*4-6
    fib=[0]*16
    for x in range(16):fib[K.power(x,d)^K.power(x^1,d)]+=1
    assert max(fib)==4
    print("slope 11 relative GF(4) witness and m=2 exception verified")
