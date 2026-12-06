"""Self-contained exact replay for the shared-two-digit five-spoke theorem."""
from itertools import combinations, product
from math import prod, isqrt
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
V=(7,11,13,17,19,23,29,31)
BASES=((2,0),(4,0),(0,2),(2,2),(4,2))
def subs(S):
    return [T for k in range(len(S)+1) for T in combinations(S,k)]
@lru_cache(None)
def luc(n):
    a,b=2,1
    for _ in range(n): a,b=b,a+b
    return a
def quotient(S,m):
    a=b=1
    for T in subs(S):
        if (len(S)-len(T))%2: b*=luc(m*prod(T))
        else: a*=luc(m*prod(T))
    v,r=divmod(a,b); assert r==0
    return v
def ns(S):
    a=quotient(S,1); b,r=divmod(quotient(S,3),a); assert r==0
    return a,b
@lru_cache(None)
def primes(n):
    a=bytearray(b'\1')*(n+1); a[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if a[p]: a[p*p::p]=b'\0'*((n-p*p)//p+1)
    return tuple(i for i,v in enumerate(a) if v)
def candidates(h,J):
    a=[bytearray(b'\1')*(J+1) for _ in range(2)]
    for p in primes(isqrt(h*J+1)):
        if h%p==0: continue
        for f,s in zip(a,(-1,1)):
            j=(-s*pow(h,-1,p))%p
            if j<=J: f[j::p]=b'\0'*((J-j)//p+1)
            k,r=divmod(p-s,h)
            if r==0 and 1<=k<=J: f[k]=1
    return [(j,h*j+s) for j in range(1,J+1) for f,s in zip(a,(-1,1)) if f[j]]
R={}
for size in (2,3):
    J=100000 if size==2 else 10000
    for S in combinations(V,size):
        k=0
        for m,N in zip((1,3),ns(S)):
            h=2*m*prod(S); cs=candidates(h,J*3//2); z=1
            for j,p in cs:
                if j>J: break
                if N%p==0:
                    k+=1
                    while N%p==0: N//=p
            for j,p in cs:
                if j<=J: continue
                if z*p>N: break
                z*=p; k+=1
            else: raise AssertionError('insufficient tail candidates')
        R[S]=k
print('PASS 168 exact unbounded pair/triple prime-count bounds')
def factor(n):
    out=[]; d=2
    while d*d<=n:
        if n%d==0:
            out.append(d)
            while n%d==0: n//=d
        d=3 if d==2 else d+2
    if n>1: out.append(n)
    return out
def state(n,p):
    a,b=0,1
    for _ in range(n): a,b=b,(a+b)%p
    return a,b
def eligible(q,m,p):
    T=2*m*q
    return state(T,p)==(0,1) and all(state(T//r,p)!=(0,1) for r in ((2,q) if m==1 else (2,3,q)))
A={}
for q in V:
    ps=[p for m,N in zip((1,3),ns((q,))) for p in factor(N) if eligible(q,m,p)]
    for b in BASES:
        h=sum(max(Counter((state(b[0]+6*i,p)[0]+state(b[1]+6*j,p)[0]**2)%p for i,j in product(range(q),repeat=2)).values()) for p in ps)
        A[b,q]=q-h//q
print('PASS exact singleton factorizations and 40 histogram bounds')
@lru_cache(None)
def threshold(L,a):
    x,y,z=a; k,l,m=(R[S] for S in combinations(L,2)); d=x*y*z
    for i,j,h in product(range(x+1),range(y+1),range(z+1)):
        if i*j*h<=k*h+l*j+m*i:
            d=min(d,(x-i)*y*z+(y-j)*x*z+(z-h)*x*y)
    return F(d,x*y*z)
for b in BASES:
    a=dict(zip(V,(6,11,12,17,19,21 if b[1]==0 or b==(0,2) else 22,27,29)))
    assert all(0<a[q]<=A[b,q] for q in V)
    margins=[]; goods=[]; complements=[]
    for U in combinations(V,5):
        T=tuple(q for q in V if q not in U)
        c=1-sum(F(R[S],prod(a[q] for q in S)) for S in subs(T) if len(S)>=2)
        assert c>0
        for C in combinations(U,2):
            L=tuple(q for q in U if q not in C)
            M=a[C[0]]*a[C[1]]-R[C]
            B=sum(F(R[tuple(sorted((C[0],q)))]*a[C[1]]+R[tuple(sorted((C[1],q)))]*a[C[0]]+R[tuple(sorted((*C,q)))],a[q]) for q in L)
            t=threshold(L,tuple(a[q] for q in L)); assert t>0 and t*M>B
            margins.append(t*M-B); goods.append(M-int(B//t)); complements.append(c)
            if U==(7,13,17,23,29) and C==(7,13):
                print('target',b,'M',M,'B',B,'threshold',t,'good',goods[-1])
    assert len(goods)==560 and min(goods)>0
    print('base',b,'PASS',len(goods),'minimum margin',min(margins),'good cores',min(goods),'complement',min(complements))
