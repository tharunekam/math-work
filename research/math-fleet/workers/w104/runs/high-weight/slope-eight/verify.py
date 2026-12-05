"""Independent scalar proof replay. Input rows are m, base modulus, output and three roots."""
import csv,sys
from pathlib import Path
from math import isqrt

def remainder(a,b):
    while a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
    return a
def gcd(a,b):
    while b:a,b=b,remainder(a,b)
    return a
class Field:
    def __init__(self,m,p):
        self.m=m;self.q=1<<m;self.poly=p
        assert p.bit_length()==m+1 and m%2
        v=2
        for i in range(1,m+1):
            v=self.mul(v,v)
            if i<=m//2:assert gcd(v^2,p)==1
        assert v==2
    def mul(self,x,y):
        z=0
        while y:
            if y&1:z^=x
            x<<=1;y>>=1
            if x&self.q:x^=self.poly
        return z
    def prod(self,x,y):
        q=self.q;a,b=x%q,x//q;c,d=y%q,y//q;t=self.mul(b,d)
        return (self.mul(a,c)^t)|((self.mul(a,d)^self.mul(b,c)^t)*q)
    def power(self,x,d):
        z=1
        while d:
            if d&1:z=self.prod(z,x)
            d>>=1;x=self.prod(x,x)
        return z
def verify(row):
    m,p,b,x,y,z,trial=map(int,row);k=Field(m,p);q=k.q
    assert q<=b<q*q
    points={a^e for a in (x,y,z) for e in (0,1)}
    assert len(points)==6 and min(points)>=0 and max(points)<q*q
    assert all(k.power(a,7*q-9)^k.power(a^1,7*q-9)==b for a in points)
    return m
if __name__=='__main__':
    with Path(sys.argv[1]).open() as src:ms=[verify(row) for row in csv.reader(src)]
    if len(sys.argv)>2 and sys.argv[2]=='all':
        need={n for n in range(5,150,2) if all(n%p for p in range(2,isqrt(n)+1))}|{9}
        assert set(ms)==need and len(ms)==len(need)
        assert all(any(m%s==0 for s in ms) for m in range(5,150,2))
        print('all 34 certified degrees and every odd half-degree from 5 through 149 covered')
    else:print('direct six-input replay in degrees',ms)
