"""W47: odd half-period implies split eigenvalues; exact rank and cover census."""
from itertools import combinations
from functools import lru_cache
from math import prod,isqrt
from fractions import Fraction as F
import json
V=(7,11,13,17,19,23,29,31)
A=dict(zip(V,(6,11,12,17,19,22,28,31)))
def subs(S): return [T for j in range(len(S)+1) for T in combinations(S,j)]
@lru_cache(None)
def luc(n):
    a,b,sg=2,1,1
    for bit in bin(n)[2:]:
        c,d,e=a*a-2*sg,a*b-sg,b*b+2*sg
        if bit=='0': a,b,sg=c,d,1
        else: a,b,sg=d,e,-1
    return a

def primitive(S,m):
    n,d=1,1
    for T in subs(S):
        if (len(S)-len(T))%2:d*=luc(m*prod(T))
        else:n*=luc(m*prod(T))
    q,r=divmod(n,d);assert r==0;return q
@lru_cache(None)
def primes(n):
    a=bytearray(b'\1')*(n+1);a[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if a[p]: a[p*p::p]=b'\0'*((n-p*p)//p+1)
    return tuple(i for i,v in enumerate(a) if v)
def candidates(h,J):
    a=bytearray(b'\1')*(J+1)
    for p in primes(isqrt(h*J+1)):
        if h%p==0:continue
        j=(-pow(h,-1,p))%p
        if j<=J:a[j::p]=b'\0'*((J-j)//p+1)
        k,r=divmod(p-1,h)
        if r==0 and 1<=k<=J:a[k]=1
    return [h*j+1 for j in range(1,J+1) if a[j] and (h*j+1)%5 in (1,4)]

def small_rank(N,h,J):
    cs=candidates(h,J*2); found=[]; z=1; k=0
    for p in cs:
        if p>h*J+1:break
        if N%p==0:
            found.append(p)
            while N%p==0:N//=p
    for p in cs:
        if p<=h*J+1:continue
        if z*p>N:break
        z*=p;k+=1
    else:raise AssertionError('insufficient tail candidates')
    return len(found)+k,found,k,p,N.bit_length()

def eligible_count(h,M):
    # number of allowed integers h*j+1 <= M, j>=1; 5 never divides h
    J=max(0,(M-1)//h); allowed=[j for j in range(1,6) if (h*j+1)%5 in (1,4)]
    return sum(max(0,(J-j)//5+1) for j in allowed)
def bit_cost(k,h):
    z=0; b=1
    while True:
        c=eligible_count(h,(1<<b)-1)
        if c>=k:return z
        z+=k-c;b+=1

def large_rank(h,B):
    # Sound deterministic superset: split congruence and small-prime wheel.
    assert h>997
    J=20*(B//(10*(h.bit_length()-1))+1)
    f=bytearray(b'\1')*(J+1)
    for p in primes(997):
        if h%p==0 or p==5:continue
        j=(-pow(h,-1,p))%p
        f[j::p]=b'\0'*((J-j)//p+1)
    cost=k=0
    for j in range(1,J+1):
        if f[j] and (h*j+1)%5 in (1,4):
            cost+=10*((h*j+1).bit_length()-1)
            if cost>=B:return k
            k+=1
    raise AssertionError('insufficient wheel tail')
R={}; cert=[]
for size in (2,3,4,5):
    for S in combinations(V,size):
        D=prod(S);t=prod(q-1 for q in S)
        if size<=3 or (size==4 and set(S)<=set((7,13,19,23,29))):
            n=primitive(S,1);m,rem=divmod(primitive(S,3),n);assert rem==0
            rows=[small_rank(x,2*j*D,100000 if size==2 else 100000) for j,x in ((1,n),(3,m))]
            R[S]=sum(x[0] for x in rows)
        else:
            rows=[large_rank(2*j*D,B) for j,B in ((1,7*t+30),(3,14*t+30))];R[S]=sum(rows)
        cert.append([S,R[S],rows])
    print('rank size',size,'max',max(R[S] for S in combinations(V,size)),flush=True)
def rem(U,S):return tuple(q for q in U if q not in S)
def w(S):return F(R[S],prod(A[q] for q in S))
@lru_cache(None)
def L(U):
    if not U:return F(1)
    return L(U[1:])-sum(w(S)*L(rem(U,S)) for S in combinations(U,2) if U[0] in S)
def full(U):return L(U)-sum(w(S)*L(rem(U,S)) for S in subs(U) if len(S)>=3)
small=min((full(U),U) for j in range(5) for U in combinations(V,j));assert small[0]>0
hist=[0]*17;minima=[None]*17; total=0; rows=[]
for U in combinations(V,5):
    H=[S for S in subs(U) if len(S)>=3];costs=[w(S)*L(rem(U,S)) for S in H];low=L(U);den=prod(A[q] for q in U)
    ints=[low*den,*[c*den for c in costs]];assert all(x.denominator==1 for x in ints)
    threshold,*ci=map(int,ints); sums=[0]
    for c in ci:sums += [v+c for v in sums]
    good=[0]*17
    for mask,s in enumerate(sums):
        if s<threshold:good[mask.bit_count()]+=1
    hist=[x+y for x,y in zip(hist,good)];total+=sum(good)
    for j in range(17):
        worst=low-sum(sorted(costs,reverse=True)[:j]);v=(worst,U)
        if minima[j] is None or v<minima[j]:minima[j]=v
    rows.append(dict(U=U,den=den,threshold=threshold,costs=ci,good=good))
U=(7,13,19,23,29); H=((7,13,23),(7,13,29),(7,23,29),(7,13,19),(7,19,23))
z=L(U)-sum(w(S)*L(rem(U,S)) for S in H)
print('target old obstruction',z,'positive?',z>0)
print('small',small,'complement',min(full(U) for U in combinations(V,3)))
print('hist',hist,'total',total)
print('minimum by high support count',[(j,str(z),U) for j,(z,U) in enumerate(minima)])
json.dump(dict(ranks=cert,rows=rows,hist=hist,total=total,minima=[[str(z),U] for z,U in minima],target=str(z if False else L(U)-sum(w(S)*L(rem(U,S)) for S in H))),open('split_rank_refined_receipt.json','w'),indent=2)
