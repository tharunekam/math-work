#!/usr/bin/env python3
"""Two-base four-spoke count and conditional cover exclusion; exact integers."""
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from math import prod, isqrt
LIMIT=1<<22
sieve=bytearray(b'\1')*(LIMIT+1);sieve[:2]=b'\0\0'
for p in range(2,isqrt(LIMIT)+1):
    if sieve[p]:sieve[p*p:LIMIT+1:p]=b'\0'*((LIMIT-p*p)//p+1)
@lru_cache(None)
def fib(n):
    if n==0:return 0,1
    a,b=fib(n//2);c=a*(2*b-a);d=a*a+b*b
    return (d,c+d) if n%2 else (c,d)
def lucas(n):a,b=fib(n);return 2*b-a
@lru_cache(None)
def count(qs,typ):
    D=prod(qs);num=den=1
    for j in range(len(qs)+1):
        for E in combinations(qs,j):
            L=lucas(prod(E));v=L if typ==1 else L*L+3
            if (len(qs)-j)%2:den*=v
            else:num*=v
    assert num%den==0
    C=num//den;assert C>0
    step=2*typ*D;hits=0
    for h in range(1,(LIMIT+1)//step+1):
        for sign in (-1,1):
            p=step*h+sign
            if p>LIMIT or not sieve[p]:continue
            if p%5 not in ({1,4} if sign==1 else {2,3}):continue
            if C%p==0:
                hits+=1
                while C%p==0:C//=p
    lo=0;hi=(C.bit_length()-1)//22+1
    while hi-lo>1:
        m=(lo+hi)//2
        if (LIMIT+1)**m<=C:lo=m
        else:hi=m
    return hits+lo

def case(B):
    single=[(count((q,),1),count((q,),3)) for q in B]
    nonsingle=[(S,count(S,1),count(S,3)) for j in range(2,len(B)+1) for S in combinations(B,j)]
    plain=sum(F(x,q)+F(y,2*q) for q,(x,y) in zip(B,single))+sum(F(x,prod(S))+F(y,2*prod(S)) for S,x,y in nonsingle)
    largest=F(0);worst=None;checks=0
    for alloc in product(*(range(y+1) for x,y in single)):
        g=[{},{}]
        for q,(x,y),a in zip(B,single,alloc):
            g[0][q]=1-F(x+a,q);g[1][q]=1-F(x+y-a,q)
        assert all(v>0 for b in g for v in b.values())
        total=F(0)
        for S,x,y in nonsingle:
            w=[1/(prod(S)*prod(b[q] for q in S)) for b in g]
            total+=x*sum(w)+y*max(w)
        checks+=1
        if total>largest:largest=total;worst=alloc
    return plain,largest,worst,checks

if __name__=='__main__':
    for B in [(7,11,13,17),(7,11,13,19),(7,11,13,23),(7,11,17,19),(7,13,17,19),(11,13,17,19),(7,11,19,23),(7,13,19,23),(7,11,13,29),(7,11,17,29)]:
        plain,bound,worst,checks=case(B)
        assert plain>=1 and bound<2
        print(B,'plain',plain,'conditional sum',bound,'allocations',checks,'worst',worst,flush=True)
