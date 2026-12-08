#!/usr/bin/env python3
# Exact integer terminal-block experiment; research only.
from math import isqrt, gcd, prod
from itertools import product
from collections import defaultdict
import json

def prime64(n):
    # Deterministic Miller-Rabin bases for every unsigned 64-bit integer.
    assert 0 <= n < 2**64
    if n<2:return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0:return n==p
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        if a%n==0:continue
        x=pow(a,d,n)
        if x in (1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True

def factor(p):
    for y in range(2,isqrt(p)+1,2):
        x=isqrt(p-y*y)
        if x*x+y*y==p and x%2:return x,y
    raise ValueError(p)
def small_block(lo,count):
    out=[]
    for p in range(lo,2*lo+1):
        if p%4==1 and prime64(p):
            out.append((p,*factor(p)))
            if len(out)==count:return out
    raise ValueError((lo,count))
def large_block(X,count):
    x=isqrt(X)+1
    if x%2==0:x+=1
    out=[]
    for y in range(2,isqrt(2*X-x*x)+1,2):
        p=x*x+y*y
        if prime64(p):
            out.append((p,x,y))
            if len(out)==count:return out
    raise ValueError((X,count))

def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def N(a):return a[0]**2+a[1]**2
def residues(z,p,I):return (z[0]+I*z[1])%p

def build(h,L,ts,t,early,terminal,early_sign,u):
    blocks=early+[terminal]; q=prod(p for P in blocks for p,_,_ in P)
    factors={p:(x,y) for P in blocks for p,x,y in P}; words=[[],[]]
    for color in (0,1):
        for g,e in product(range(h),range(L)):
            support={}; F=(1,0); G=(1,0); early_groups=[]
            for j,P in enumerate(early):
                T=ts[j]; shift=e if color==0 else 0
                S=[P[(g*T+shift+r)%len(P)] for r in range(T)]; early_groups.append(tuple(p for p,_,_ in S))
                for r,(p,x,y) in enumerate(S):
                    sign=early_sign if color==0 else -early_sign*(-1 if r==e else 1)
                    F=mul(F,(x,sign*y)); support[p]=sign
            term=terminal[g*t:(g+1)*t]
            for p,x,y in term:
                sign=1 if color==0 else -1
                G=mul(G,(x,sign*y)); support[p]=sign
            D=mul(F,G); z=(1,0)
            # Direct product of unomitted rational primes and omitted conjugate factors.
            for p,(x,y) in factors.items():
                z=mul(z,(p,0) if p not in support else (x,-support[p]*y))
            assert mul(z,D)==(q,0)
            z=(u*z[0],u*z[1]) if color==0 else (-z[1],z[0])
            words[color].append(dict(g=g,e=e,F=F,G=G,D=D,z=z,S=support,early=early_groups,T=tuple(p for p,_,_ in term)))
    A,B=words
    assert len(A)==len(B)==h*L and len({w['z'] for w in A+B})==2*h*L
    assert all(len({w['early'][j] for w in A})==h*L for j in range(len(early)))
    return q,factors,A,B

def verify(h,L,ts,t,early,terminal,early_sign,u,R2,strict):
    q,factors,A,B=build(h,L,ts,t,early,terminal,early_sign,u);n=len(A)
    assert u%2 and gcd(u,q)==1
    pmin=min(p for p,_,_ in terminal)
    assert all(N(a['F'])<=R2 for a in A)
    if strict:assert pmin>4*R2
    palette=set();G=0;C=Bad=checks=0; badmax=0; maxpin=0; erase=defaultdict(int);outside_checks=0
    for ai,a in enumerate(A):
        low={}; hist=defaultdict(int);pbad=0
        for bi,b in enumerate(B):
            ax,ay=a['z']; bx,by=b['z'];label=(ax-bx)**2+(ay-by)**2
            palette.add(label);G=gcd(G,label);hist[label]+=1
            for p in factors:
                sa=a['S'].get(p);sb=b['S'].get(p)
                if sa is None and sb is None:assert label%(p*p)==0
                elif sa is not None and sb is not None:assert (label%p!=0)==(sa!=sb)
                else:assert label%p==0
                checks+=1
            visible=[];e=0
            for p in b['T']:
                if p in a['T']:
                    assert label%p!=0;visible.append(p)
                else:
                    x,y=factors[p];I=-x*pow(y,-1,p)%p
                    eq=(residues(a['D'],p,I)+I*u*residues(b['D'],p,I))%p==0
                    assert eq==(label%(p*p)==0);outside_checks+=1
                    if eq: e+=1;C+=1;erase[bi,p,a['g']]+=1
                    else:visible.append(p)
            assert e==t-len(visible)
            if label in low:assert low[label][0]==e and (e>=t or low[label][1]==b['g'])
            else:low[label]=(e,b['g'])
            pbad+=e>=t
        Bad+=pbad;badmax=max(badmax,pbad);maxpin=max(maxpin,max(hist.values()))
    assert all(G%p for p in factors)
    assert 2*len(palette)*n>=n*n-Bad and Bad*t<=C
    mx=max(erase.values(),default=0)
    if strict:
        assert mx<=1 and C<=n*t*(h-1) and Bad<=n*(h-1)
        assert 2*len(palette)>=n-h+1
    return dict(h=h,L=L,ts=ts,t=t,n=n,u=u,R2=str(R2),pmin=str(pmin),strict=strict,K=len(palette),gcd=str(G),C=C,Bad=Bad,max_erasing_fiber=mx,maxpin=maxpin,badmax=badmax,checks=checks,outside_checks=outside_checks,pairs=n*n,terminal_primes=[[str(p),str(x),str(y)] for p,x,y in terminal],early_primes=[[p for p,_,_ in P] for P in early])

def main():
    results=[]
    for h,L,ts,t,los in [(3,2,[2,2],2,[100,500]),(3,3,[3,3],3,[100,1000]),(5,3,[3,3],4,[200,1000]),(10,2,[2,2],3,[500,3000]),(20,2,[2,2],3,[1000,10000])]:
        early=[small_block(lo,h*T) for lo,T in zip(los,ts)]
        R2=prod(max(p for p,_,_ in P)**T for P,T in zip(early,ts)); X=4*R2+1
        terminal=large_block(X,h*t)
        for u in (1,3,7):results.append(verify(h,L,ts,t,early,terminal,1,u,R2,True))
    # Deliberately fail the height hypothesis; produce actual repeated erasures at p=2677.
    h=3;L=2;ts=[2,2];t=2;early=[small_block(lo,h*T) for lo,T in zip([100,500],ts)]
    terminal=small_block(2677,h*t);assert terminal[0][0]==2677
    terminal[0],terminal[2]=terminal[2],terminal[0]
    q,fac,A,B=build(h,L,ts,t,early,terminal,-1,1);a,a1=A[:2];b=B[2]
    p=2677;x,y=fac[p];I=-x*pow(y,-1,p)%p
    assert residues(a['D'],p,I)==residues(a1['D'],p,I)!=0
    u=(I*residues(a['D'],p,I)*pow(residues(b['D'],p,I),-1,p))%p
    if u%2==0:u+=p
    while gcd(u,q)!=1:u+=2*p
    R2=prod(max(p for p,_,_ in P)**T for P,T in zip(early,ts))
    result=verify(h,L,ts,t,early,terminal,-1,u,R2,False);assert result['max_erasing_fiber']>=2
    results.append(result)
    return dict(scopes=results,low_height_counterexample=dict(p=p,u=u,root=I,F=[list(a['F']),list(a1['F'])],difference=[a['F'][0]-a1['F'][0],a['F'][1]-a1['F'][1]],A_group=0,B_group=1,B_word=0))
if __name__=='__main__':print(json.dumps(main(),indent=2))
