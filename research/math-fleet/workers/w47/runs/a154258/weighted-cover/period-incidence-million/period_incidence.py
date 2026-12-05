#!/usr/bin/env python3
"""Exact full-state-period incidence peel. No quadratic period tables.
A group whose maximal possible forbidden-index density is <1 can be restored
on an even stride preserving all outside tests. The base exclusion is assumed.
"""
from math import isqrt
from fractions import Fraction
from collections import defaultdict
import heapq, json, argparse

def sieve(n):
    spf=list(range(n+1))
    for p in range(2,isqrt(n)+1):
        if spf[p]==p:
            for j in range(p*p,n+1,p):
                if spf[j]==j:spf[j]=p
    return spf

def factors(n,spf):
    out={}
    while n>1:
        q=spf[n];out[q]=out.get(q,0)+1;n//=q
    return out

def fib(n,p):
    a,b=0,1
    for bit in bin(n)[2:]:
        c=a*(2*b-a)%p;d=(a*a+b*b)%p
        a,b=(d,(c+d)%p) if bit=='1' else (c,d)
    return a,b

def period_data(B):
    spf=sieve(2*(B+1))
    D={}
    for p in range(3,B+1,2):
        if spf[p]!=p:continue
        T=20 if p==5 else p-1 if p%5 in (1,4) else 2*(p+1)
        assert fib(T,p)==(0,1)
        for q in factors(T,spf):
            while T%q==0 and fib(T//q,p)==(0,1):T//=q
        fac=factors(T,spf)
        assert fib(T,p)==(0,1) and all(fib(T//q,p)!=(0,1) for q in fac)
        D[p]=fac
    return D

def base_max(D,C):
    base={2:1,3:1}
    for p,fac in D.items():
        if p<=C:
            for q,e in fac.items():base[q]=max(base.get(q,0),e)
    return base

def solve(B,C):
    D=period_data(B);base=base_max(D,C)
    active={p for p in D if p>C}
    groups=defaultdict(set);membership=defaultdict(list);weights=defaultdict(Fraction)
    for p in sorted(active):
        for q,e in D[p].items():
            for j in range(base.get(q,0)+1,e+1):
                key=(q,j);groups[key].add(p);membership[p].append(key)
                weights[key]+=Fraction(2,q**(e-j+1))
    queue=[]
    for key,w in weights.items():
        if w<1:heapq.heappush(queue,(-key[0],-key[1]))
    rounds=[]
    while queue:
        q,j=map(lambda x:-x,heapq.heappop(queue));key=(q,j);G=groups[key]
        if not G or weights[key]>=1:continue
        ps=sorted(G);w=weights[key];rounds.append([q,j,str(w),ps])
        for p in ps:
            active.remove(p)
            for k in membership[p]:
                qq,jj=k;groups[k].remove(p)
                old=weights[k];weights[k]-=Fraction(2,qq**(D[p][qq]-jj+1))
                if weights[k]<1<=old:heapq.heappush(queue,(-qq,-jj))
    return {'bound':B,'core':C,'prime_count':len(D),'base_prime_count':sum(p<=C for p in D),'rounds':rounds,'unremoved':sorted(active),'removed':sum(len(r[3]) for r in rounds)}

def verify(c):
    D=period_data(c['bound']);base=base_max(D,c['core']);active={p for p in D if p>c['core']}
    # Build independent index; use it only to enumerate current full groups.
    incidence=defaultdict(set)
    for p in active:
        for q,e in D[p].items():
            for j in range(base.get(q,0)+1,e+1):incidence[q,j].add(p)
    for q,j,w,ps in c['rounds']:
        assert j>base.get(q,0)
        G=incidence[q,j]&active;assert G and sorted(G)==ps
        E=max(D[p][q] for p in G);den=q**(E-j+1)
        num=sum(2*q**(E-D[p][q]) for p in G)
        assert num<den and Fraction(num,den)==Fraction(w)
        active.difference_update(G)
    assert sorted(active)==c['unremoved'] and c['removed']==sum(len(r[3]) for r in c['rounds'])
    assert c['prime_count']==len(D) and c['base_prime_count']==sum(p<=c['core'] for p in D)
    return True

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--limit',type=int,default=100000);ap.add_argument('--core',type=int,default=2300);ap.add_argument('--out',default='incidence.json');ap.add_argument('--verify',action='store_true');a=ap.parse_args()
    if a.verify:c=json.load(open(a.out))
    else:c=solve(a.limit,a.core);json.dump(c,open(a.out,'w'),separators=(',',':'))
    assert verify(c)
    print({k:v for k,v in c.items() if k not in ('rounds','unremoved')});print('groups',len(c['rounds']),'unremoved',len(c['unremoved']),'max_weight',max((Fraction(r[2]) for r in c['rounds']),default=0),'largest_removed',max((p for r in c['rounds'] for p in r[3]),default=0));print('verified')
