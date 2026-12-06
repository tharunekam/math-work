from math import gcd
from pathlib import Path
def rem(a,b):
    while a and a.bit_length()>=b.bit_length(): a^=b<<(a.bit_length()-b.bit_length())
    return a
def pgcd(a,b):
    while b: a,b=b,rem(a,b)
    return a
def mul(a,b,p):
    x=0
    while b:
        if b&1: x^=a
        b>>=1
        a<<=1
    return rem(x,p)
def power(a,k,p):
    r=1
    while k:
        if k&1:r=mul(r,a,p)
        a=mul(a,a,p)
        k>>=1
    return r
seen=set()
for line in Path(__file__).with_name("direct_witnesses.tsv").read_text().splitlines():
    n,p,A,B,d,y,x0,x1,x2=map(int,line.split()[:9]);M=2**n-1
    assert (n,A) not in seen;seen.add((n,A))
    assert p.bit_length()==n+1 and p&1;u=2
    for i in range(1,n+1):
        u=mul(u,u,p)
        if i<=n//2:assert pgcd(u^2,p)==1
    assert u==2 and A*B==M and gcd(d,M)==1 and d*d%M==1 and gcd(d-1,M)==A and gcd(d+1,M)==B
    xs=[x0,x1,x2];pts=xs+[x^1 for x in xs]
    assert len(set(pts))==6 and all(0<=x<=M and power(x,d,p)^power(x^1,d,p)==y for x in pts)
print("PASS",len(seen),"irreducible fields and",6*len(seen),"original-field derivative inputs")
