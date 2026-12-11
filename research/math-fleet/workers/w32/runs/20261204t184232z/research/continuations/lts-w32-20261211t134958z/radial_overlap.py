#!/usr/bin/env python3
"""Type-dependent cosets and disjoint full masks: all actual cross labels."""
from simplex_rooks import primes,factor,mul,norm
from itertools import product
from math import gcd,prod
import json

def val(d,p):
    v=0
    while d%p==0: d//=p;v+=1
    return v

def run(r,E,mode):
    m=(1<<r)-1;b=len(E);N=b*m;P=primes(5,N//2)+primes(1009,N-N//2);Q=prod(P);F=list(map(factor,P));assert len(set(P))==N
    cols=list(range(1,m+1)) if mode!='disjoint-basis' else [1<<(j%r) for j in range(m)]
    A=[];B=[]; quotas=[{},{}]; rawradius=0
    for bits in product((0,1),repeat=b):
        t=tuple(E[i][v] for i,v in enumerate(bits));parity=sum(bits)%2
        for a in range(m+1):
            z=(1,0);pos=neg=full=0
            for k,(p,(x,y)) in enumerate(zip(P,F)):
                i,j=divmod(k,m)
                if t[i]==j+1:z=mul(z,(p,0));full|=1<<k
                elif (a&cols[j]).bit_count()%2:z=mul(z,(x,-y));neg|=1<<k
                else:z=mul(z,(x,y));pos|=1<<k
            rawradius=max(rawradius,norm(z));hi=a>>(r-1)
            if mode=='overlap-common': aa=bb=hi==0
            elif mode=='overlap-cosets': aa=hi==parity;bb=hi!=parity
            else:aa=parity==0;bb=parity==1
            if aa:A.append((z,pos,neg,full));quotas[0][full]=quotas[0].get(full,0)+1
            if bb:B.append((z,pos,neg,full));quotas[1][full]=quotas[1].get(full,0)+1
    n=len(A);assert len(B)==n and rawradius<Q**4
    AX=[((z[0]-1)//2,z[1]//2) for z,*_ in A];BX=[((-z[0]-1)//2,-z[1]//2) for z,*_ in B]
    assert len(set(AX))==len(set(BX))==n and set(AX).isdisjoint(BX)
    K=set(); g=0; supports={}; maskall=(1<<N)-1; decoded={}; typechecks=0; sameedges=0; palbytype={};minA=n
    for z,pos,neg,full in A:
        pin=set()
        for w,u,v,ff in B:
            d=((z[0]+w[0])**2+(z[1]+w[1])**2)//4
            assert d>0;pin.add(d);g=gcd(g,d)
            mask=maskall^((pos&v)|(neg&u))
            if mask not in supports:supports[mask]=prod(p for k,p in enumerate(P) if mask&(1<<k))
            assert gcd(d,Q)==supports[mask]
            if full==ff:
                sameedges+=1;actual=0
                for k,p in enumerate(P):
                    e=val(d,p)
                    if e and e%2==0:actual|=1<<k
                    typechecks+=1
                assert actual==full
                assert decoded.setdefault(d,full)==full
                palbytype.setdefault(full,set()).add(d)
        minA=min(minA,len(pin));K.update(pin)
    lb=sum(max(quotas[0][c],quotas[1][c]) for c in quotas[0].keys()&quotas[1].keys())
    assert len(decoded)>=lb and all(len(palbytype[c])>=max(quotas[0][c],quotas[1][c]) for c in palbytype)
    K0=len(K);del K;NA=list(map(norm,AX));NB=list(map(norm,BX));replay=set();minB=n
    for j,(u,v) in enumerate(BX):
        pin={NA[i]+NB[j]-2*(x*u+y*v) for i,(x,y) in enumerate(AX)}
        minB=min(minB,len(pin));replay.update(pin)
    assert len(replay)==K0
    return dict(r=r,rows=E,mode=mode,n=n,K=K0,actual_supports=len(supports),gcd=str(g),gcd_target=gcd(g,Q),min_A=minA,min_B=minB,raw_radius2_bits=rawradius.bit_length(),overlap_types=len(palbytype),overlap_bound=lb,same_type_labels=len(decoded),same_type_edges=sameedges,valuation_tests=typechecks,complete_edges=n*n,independent_replay_edges=n*n,support_gcd_tests=n*n)
if __name__=='__main__':
    cases=[(3,[(2,7),(1,5),(1,3),(4,6)]),(3,[(2,7),(3,6),(1,3),(1,4),(5,7),(4,6)]),(4,[(9,15),(4,12),(2,7),(13,14),(5,8),(1,11)])]
    for r,E in cases:
        for mode in ['overlap-common','overlap-cosets','disjoint-simplex','disjoint-basis']:
            print(json.dumps(run(r,E,mode)),flush=True)
