# Reproduce after: g++ -O3 -std=c++17 audit.cpp -o audit
# ./audit > witnesses.tsv 2> audit.log
from math import gcd
from collections import Counter
from sympy import Poly, symbols
X=symbols('X')
models=set(); counts=Counter(); keys=set()
def mul(x,y,p):
    q=1<<(p.bit_length()-1); z=0
    while y:
        if y&1:z^=x
        y>>=1;x<<=1
        if x&q:x^=p
    return z
def pw(x,n,p):
    z=1
    while n:
        if n&1:z=mul(z,x,p)
        x=mul(x,x,p);n>>=1
    return z
def rem(A,B,p):
    A=list(A);B=list(B)
    while A and not A[-1]:A.pop()
    while B and not B[-1]:B.pop()
    assert B
    inv=pw(B[-1],(1<<(p.bit_length()-1))-2,p)
    while len(A)>=len(B):
        k=len(A)-len(B);c=mul(A[-1],inv,p)
        for j,b in enumerate(B):A[k+j]^=mul(c,b,p)
        while A and not A[-1]:A.pop()
    return A
def irreducible(t,c,m,p):
    H=[c,t,t,1];r=[0,1]
    for _ in range(m):
        s=[0]*(2*len(r)-1)
        for i,x in enumerate(r):s[2*i]=mul(x,x,p)
        r=rem(s,H,p)
    r+=(max(0,2-len(r)))*[0];r[1]^=1
    while r and not r[-1]:r.pop()
    while r:H,r=r,rem(H,r,p)
    return len(H)==1
for line in open('witnesses.tsv'):
    m,p,a,b,k,w,t,c=map(int,line.split());q=1<<m;M=q-1
    if p not in models:
        assert p.bit_length()==m+1 and Poly(sum(X**i for i in range(m+1) if p>>i&1),X,modulus=2).is_irreducible;models.add(p)
    assert (m,a,b) not in keys;keys.add((m,a,b))
    assert 0<a<b<=63 and b%2 and gcd(a,b)==1 and (a,b)!=(5,7) and gcd(b*(b-a),M)==1
    assert (b*k+a)%M==0 and gcd(1+k,M)==1
    wa,wb=pw(w,a,p),pw(w,b,p)
    assert mul(t,wa^1,p)==wa and mul(c,wb^1,p)==wb
    A,B=pw(c,k,p),pw(c^1,k,p)
    assert A!=B and mul(t,A^B,p)==B and mul(t,t,p)!=c
    assert irreducible(t,c,m,p)
    assert mul(A^B,c,p)^B
    counts[m]+=1
for line in open('audit.log'):
    if not line.startswith('MISS '):continue
    _,m,a,b,k=line.split();m,a,b,k=map(int,(m,a,b,k));q=1<<m
    p=next(p for p in models if p.bit_length()==m+1)
    for c in range(2,q):
        A,B=pw(c,k,p),pw(c^1,k,p)
        if A==B:continue
        t=mul(B,pw(A^B,q-2,p),p)
        assert not irreducible(t,c,m,p)
print('Independent irreducible field models:',len(models),'witness cubics:',sum(counts.values()),'by m:',dict(counts))
print('All reported misses exhaustively replayed in c coordinates.')
