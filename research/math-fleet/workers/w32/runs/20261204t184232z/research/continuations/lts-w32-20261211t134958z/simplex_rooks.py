#!/usr/bin/env python3
from itertools import product
from math import gcd,isqrt,prod
import json

def primes(start,n):
    out=[]; p=start+(1-start)%4
    while len(out)<n:
        if all(p%d for d in range(2,isqrt(p)+1)):out.append(p)
        p+=4
    return out

def factor(p):
    for x in range(1,isqrt(p)+1,2):
        y=isqrt(p-x*x)
        if x*x+y*y==p:return x,y
    raise AssertionError(p)
def mul(z,w):return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]
def norm(z):return z[0]*z[0]+z[1]*z[1]
def run(r,E,mode):
    m=(1<<r)-1; b=len(E); n=(m+1)*(1<<b); N=m*b
    P=primes(5,N//2)+primes(1009,N-N//2); Q=prod(P); fac=list(map(factor,P)); assert len(set(P))==N
    cols=list(range(1,m+1)) if mode=='simplex' else [1<<(i%r) for i in range(m)]
    signs=[tuple((s&c).bit_count()%2 for c in cols) for s in range(m+1)]
    assert len(set(signs))==m+1 and all(any(j not in e for e in E) for j in range(1,m+1))
    Z=[]
    for t in product(*E):
        for s in signs:
            z=(1,0); plus=minus=full=0
            for i,p in enumerate(P):
                k,j=divmod(i,m); x,y=fac[i]
                if t[k]==j+1: z=mul(z,(p,0));full|=1<<i
                elif s[j]: z=mul(z,(x,-y));minus|=1<<i
                else:z=mul(z,(x,y));plus|=1<<i
            assert z[0]%2==1 and z[1]%2==0
            Z.append((z,plus,minus,full))
    A=[((z[0]-1)//2,z[1]//2) for z,*_ in Z];B=[((-z[0]-1)//2,-z[1]//2) for z,*_ in Z]
    assert len(set(A))==len(set(B))==n and set(A).isdisjoint(B)
    fullmask=(1<<N)-1; K=set(); patterns=set(); g=0; checked=0; clean=0
    for i,(z,p,q,f) in enumerate(Z):
        for j in range(i,n):
            w,u,v,h=Z[j]; D=((z[0]+w[0])**2+(z[1]+w[1])**2)//4
            assert D>0; K.add(D);g=gcd(g,D);mask=fullmask^((p&v)|(q&u));patterns.add(mask)
            clean+=(1 if i==j else 2)*(mask==(f|h))
            for k,prime_ in enumerate(P): assert (D%prime_==0)==bool(mask&(1<<k))
            checked+=N
    assert g==1
    predicted=sum(prod((1,2,3)[s[u-1]+s[v-1]] for u,v in E) for s in signs)
    assert len(patterns)==predicted
    radius2=max(map(norm,A+B));assert radius2<Q**4
    K0=len(K);del K
    NA=list(map(norm,A));NB=list(map(norm,B)); K=set(); pinmin=n
    for i,(x,y) in enumerate(A):
        pin={NA[i]+NB[j]-2*(x*u+y*v) for j,(u,v) in enumerate(B)}
        pinmin=min(pinmin,len(pin)); K.update(pin)
    assert len(K)==K0
    return dict(r=r,m=m,rows=E,mode=mode,n=n,primes=P,complete_palette=K0,minimum_pin=pinmin,actual_supports=len(patterns),predicted_supports=predicted,clean_ordered=clean,gcd=g,radius2_bits=radius2.bit_length(),Q4_bits=(Q**4).bit_length(),ordered_pairs=n*n,separate_replay_pairs=n*n,support_tests=checked)

if __name__=='__main__':
    cases=[(2,[(1,2),(1,3),(2,3)]),(3,[(2,7),(1,5),(1,3),(4,6)]),(3,[(2,7),(3,6),(1,3),(1,4),(5,7),(4,6)]),(4,[(9,10),(1,12),(11,14),(2,7)]),(4,[(9,15),(4,12),(2,7),(13,14),(5,8),(1,11)])]
    for r,E in cases:
        for mode in ['simplex','basis-control']:
            print(json.dumps(run(r,E,mode)),flush=True)
