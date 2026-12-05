"""Deterministic construction and independent verification of the finite cubic Gold cases."""
from functools import cache
from math import gcd,isqrt
import json,random,sys


class Field:
    def __init__(self,n):
        self.n=n
        self.size=1<<n
        self.N=self.size-1
        for low in range(3,200000,2):
            self.mod=self.size|low
            x=2
            for j in range(1,n+1):
                x=self.mul(x,x)
                if j<=n//2 and self.pgcd(x^2,self.mod)!=1:
                    break
            if j==n and x==2:
                break
        else: raise ValueError(n)
        for u in range(2,1000):
            w=self.pow(u,self.N//3)
            if w!=1:
                self.w=w
                break
        assert self.mul(self.w,self.w)==(self.w^1)

    @staticmethod
    def pgcd(a,b):
        while b:
            while a.bit_length()>=b.bit_length():
                a ^= b<<(a.bit_length()-b.bit_length())
            a,b=b,a
        return a

    def mul(self,x,y):
        v=0
        while y:
            if y&1:
                v^=x
            x<<=1
            if x&self.size:
                x^=self.mod
            y>>=1
        return v

    def pow(self,x,e):
        v=1
        while e:
            if e&1:
                v=self.mul(v,x)
            x=self.mul(x,x)
            e>>=1
        return v

    def verify(self,row):
        n,s,t=row["n"],row["s"],row["t"]
        d=(1<<s)+1+(self.N//3)*t
        pts=row["inputs"]
        assert row["modulus"]==self.mod and gcd(d,self.N)==1
        assert len(set(pts))==6 and min(pts)>=0 and max(pts)<self.size
        assert all(self.pow(x,d)^self.pow(x^1,d)==row["output"] for x in pts)


def residual(n,s):
    D=1<<s
    S=1<<n
    G=2+243*(D*(D-1)-2)+162*(2*D+5)
    return S+1<=G*(1<<(n//2))+81*(2*D+5)


def cases(max_s):
    for s in range(2,max_s+1,2):
        # Above this endpoint the exact quadratic is strictly positive and increasing.
        n=14
        while residual(n,s):
            if gcd(s,n)==2:
                N=(1<<n)-1
                for t in (1,2):
                    if gcd(N,(1<<s)+1+t*(N//3))==1:
                        yield n,s,t
            n+=4


if __name__=='__main__':
    data=[json.loads(x) for x in open(sys.argv[1])]
    max_s=int(sys.argv[2])
    expected=set(cases(max_s))
    index={(v['n'],v['s'],v['t']):v for v in data}
    assert len(data)==len(index) and set(index)==expected
    for n in sorted({k[0] for k in expected}):
        F=Field(n)
        for key in sorted(expected):
            if key[0]==n:
                F.verify(index[key])
    print(f"Verified all {len(data)} residual unit cases for every even Gold index 2 through {max_s}.")
