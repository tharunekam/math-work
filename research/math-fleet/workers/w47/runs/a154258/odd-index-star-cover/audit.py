#!/usr/bin/env python3
"""Exact integer certificates for star-shaped Fibonacci-state-period families.
No third-party dependencies. A failed bound is explicitly retained as unresolved.
"""
import math,json
from fractions import Fraction

def fibpair(n):
    if not n:return 0,1
    a,b=fibpair(n//2); c=a*(2*b-a); d=a*a+b*b
    return (d,c+d) if n%2 else (c,d)

def state_gcd(n):
    a,b=fibpair(n);return math.gcd(a,b-1)

def prime(n):
    if n<2:return False
    if n%2==0:return n==2
    return all(n%d for d in range(3,math.isqrt(n)+1,2))

def cand(q,i):return 2*(i//2+1)*q+(-1 if i%2==0 else 1)
def lower(q,i,k):
    return math.prod(cand(q,j) for j in range(i,i+k))
def threshold(B):
    # q(q-1)>3*(13/8)^(B/2) gives determinant/product exclusion.
    R=3*Fraction(13,8)**(B//2)
    Q=2
    while Q*(Q-1)<=R: Q+=1
    return Q

def row(B,q,limit=8192):
    G=state_gcd(B*q); N=G; base=state_gcd(B); counted=[]; stripped=[]
    def strip(p):
        nonlocal N
        if N%p==0:
            a=0
            while N%p==0:N//=p;a+=1
            stripped.append([p,a])
            if base%p:counted.append(p)
    if q==5:strip(5)
    i=0
    while True:
        k=q-len(counted)
        if k<=0:status='not_excluded_count';break
        if lower(q,i,k)>N:status='excluded';break
        if i>=limit:status='not_excluded_limit';break
        p=cand(q,i);i+=1
        if N%p==0 and prime(p):strip(p)
    return {'B':B,'q':q,'G':str(G),'base_G':str(base),'processed':i,'stripped':stripped,'counted':counted,'remaining':str(N),'status':status,'lower':str(lower(q,i,max(0,q-len(counted))))}

def run():
    result=[]
    for B in range(2,49,2):
        Q=threshold(B)
        qs=[q for q in range(5,max(6,Q)) if prime(q) and B%q]
        rows=[row(B,q) for q in qs]
        result.append({'B':B,'Q':Q,'rows':rows,'unresolved':[r['q'] for r in rows if r['status']!='excluded']})
        print(B,Q,len(rows),result[-1]['unresolved'],flush=True)
    with open('certificates.json','w') as f:json.dump(result,f,indent=2)
if __name__=='__main__':run()
