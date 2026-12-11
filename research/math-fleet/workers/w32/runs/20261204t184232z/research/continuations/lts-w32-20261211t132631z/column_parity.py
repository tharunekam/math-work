#!/usr/bin/env python3
"""Balanced repeated-column parity masks, exact full palettes and matched control."""
from itertools import product, permutations
from math import isqrt, gcd, factorial, prod
from collections import Counter
import json

def factor(p):
    assert p%4==1 and all(p%d for d in range(2,isqrt(p)+1))
    for x in range(1,isqrt(p)+1,2):
        y=isqrt(p-x*x)
        if y*y+x*x==p:return x,y
    raise ValueError(p)

def mul(z,w): return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def norm(z):return z[0]**2+z[1]**2

def gen_types(m,a):
    # multiset recursion, not an m^b enumeration
    out=[]; cnt=[a]*m
    def f(t):
        if len(t)==m*a:out.append(tuple(t));return
        for j in range(m):
            if cnt[j]:cnt[j]-=1;f(t+[j]);cnt[j]+=1
    f([]); assert len(out)==factorial(m*a)//factorial(a)**m
    return out

def make(P,m,a,mode):
    b=m*a; assert len(P)==b*m
    fac=list(map(factor,P)); T=gen_types(m,a)
    S=[s for s in product((-1,1),repeat=m) if (prod(s)==1 if mode=='parity' else s[0]==s[1])]
    assert len(S)==2**(m-1)
    out=[]
    for t in T:
        for s in S:
            z=(1,0); pos=neg=full=0
            for i,p in enumerate(P):
                k,j=divmod(i,m); x,y=fac[i]
                if t[k]==j:z=mul(z,(p,0));full|=1<<i
                else:
                    z=mul(z,(x,s[j]*y))
                    if s[j]>0:pos|=1<<i
                    else:neg|=1<<i
            assert z[0]%2==1 and z[1]%2==0
            out.append((z,t,s,pos,neg,full))
    assert len(out)==len(T)*len(S)
    assert len(set(q[0] for q in out))==len(out)
    assert not set(q[0] for q in out)&set((-q[0][0],-q[0][1]) for q in out)
    return out

def evaluate(P,m,a,mode,verify_support=True):
    Z=make(P,m,a,mode); n=len(Z); Q=prod(P); mask=(1<<len(P))-1
    A=[((z[0]-1)//2,z[1]//2) for z,*_ in Z]
    B=[((-z[0]-1)//2,-z[1]//2) for z,*_ in Z]
    assert set(A).isdisjoint(B)
    palette=set(); support_patterns=set(); selected_supports=set(); clean=0; support_tests=0; total=0; g=0
    for i,(z,t,s,pos,neg,full) in enumerate(Z):
        for j in range(i,n):
            w,u,v,Pp,Nn,F=Z[j]; d=((z[0]+w[0])**2+(z[1]+w[1])**2)//4
            mult=1 if i==j else 2; total+=mult
            assert d>0;palette.add(d);g=gcd(g,d)
            expected=mask^((pos&Nn)|(neg&Pp))
            support_patterns.add(expected)
            if expected==(full|F):clean+=mult
            if mode=='parity' and s[0]==v[0] and all(s[l]==-v[l] for l in range(1,m)):
                selected_supports.add(expected)
            if verify_support:
                for pidx,p in enumerate(P):assert (d%p==0)==bool(expected&(1<<pidx))
                support_tests+=len(P)
    assert total==n*n and g==1
    radius2=max(map(norm,A+B)); assert radius2<Q**4
    if mode=='parity':assert clean==0
    # Full independent distance replay: normalized coordinate dot product, all ordered edges.
    K=len(palette); del palette
    N_A=list(map(norm,A));N_B=list(map(norm,B));replay=set();min_pin=n
    for i,(x,y) in enumerate(A):
        pin=set()
        for j,(u,v) in enumerate(B):
            d=N_A[i]+N_B[j]-2*(x*u+y*v)
            pin.add(d)
        min_pin=min(min_pin,len(pin));replay.update(pin)
    assert len(replay)==K
    # Bound via support sequences with common column-0 full positions when a divisible by m.
    # This exact integer lower bound is meaningful for a divisible by m; finite tests here
    # are smaller, and the coarse capacity inequality is always checked.
    t=len(gen_types(m,a));coarse_num=t*t*2**(m-1);coarse_den=2*3**(m*a)
    if mode=='parity': assert K*coarse_den>=coarse_num
    return {'m':m,'a':a,'b':m*a,'P':P,'mode':mode,'types':t,'n':n,'K':K,'min_pin':min_pin,'complete_ordered_pairs':total,'separate_replay_pairs':n*n,'support_tests_unordered':support_tests,'clean_ordered_edges':clean,'actual_support_patterns':len(support_patterns),'one_agreement_support_patterns':len(selected_supports),'primitive_gcd':g,'radius2':str(radius2),'Q':str(Q)}

if __name__=='__main__':
    cases=[(3,1,[5,13,17,29,37,41,1009,1013,1021]),(3,2,[5,13,17,29,37,41,53,61,73,1009,1013,1021,1033,1049,1061,1069,1093,1097]),(5,1,[5,13,17,29,37,41,53,61,73,89,1009,1013,1021,1033,1049,1061,1069,1093,1097,1109,1117,1129,1153,1181,1193])]
    rows=[]
    for m,a,P in cases:
        for mode in ['parity','repeat-control']:
            rows.append(evaluate(P,m,a,mode))
            print(json.dumps(rows[-1]),flush=True)
