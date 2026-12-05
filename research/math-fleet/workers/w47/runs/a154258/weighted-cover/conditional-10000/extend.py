#!/usr/bin/env python3
"""Exact conditional extension of an existing finite prime-cover exclusion.
The input core (default all odd primes <=2200) is NOT reverified here.
All removal claims are verified by modular Fibonacci enumeration and rational bounds.
"""
from math import gcd, lcm
from fractions import Fraction
from collections import Counter
from functools import lru_cache
import json, argparse

def primes(B):
    a=bytearray(b'\1')*(B+1); a[:2]=b'\0\0'
    for p in range(2,int(B**.5)+1):
        if a[p]: a[p*p:B+1:p]=b'\0'*((B-p*p)//p+1)
    return [p for p in range(3,B+1,2) if a[p]]

def periods(p):
    a,b=0,1; f=[]; half=None
    while True:
        f.append(a); a,b=b,(a+b)%p
        if (a,b)==(0,p-1): half=len(f)
        if (a,b)==(0,1): break
    T=len(f); S=half or T
    sq=[x*x%p for x in f[:S]]
    assert all(x*x%p==sq[i%S] for i,x in enumerate(f))
    return T,S,f,sq

def factor(n):
    d={}; q=2
    while q*q<=n:
        while n%q==0: d[q]=d.get(q,0)+1;n//=q
        q+=1
    if n>1:d[n]=1
    return d

def solve(B,C):
    ps=primes(B); D={p:periods(p) for p in ps}
    core=[p for p in ps if p<=C]; active=set(p for p in ps if p>C)
    coreT=lcm(6,*(D[p][0] for p in core)); coreS=lcm(6,*(D[p][1] for p in core))
    fact={p:[factor(D[p][i]) for i in (0,1)] for p in active}
    cf=[factor_lcm(core, D, i) for i in (0,1)]
    @lru_cache(None)
    def fiber(p,i,g):
        m=D[p][i]; seq=D[p][i+2]; assert m%g==0
        # gcd fibers: a uniform progression with this gcd visits each entry once.
        maxc=0
        for r in range(g):
            maxc=max(maxc,max(Counter(seq[r::g]).values()))
        return Fraction(maxc,m//g)
    rounds=[]
    while active:
        # Candidate groups share a prime-power coordinate outside the base.
        groups=set()
        for i in (0,1):
            powers={}
            for p in active:
                for q,e in fact[p][i].items():
                    if e>cf[i].get(q,0):
                        for k in range(cf[i].get(q,0)+1,e+1):powers.setdefault((q,k),set()).add(p)
            groups.update(tuple(sorted(g)) for g in powers.values())
        best=None
        for G in sorted(groups,key=lambda g:(len(g),g)):
            outside=active.difference(G)
            lt=lcm(coreT,*(D[p][0] for p in outside));ls=lcm(coreS,*(D[p][1] for p in outside))
            rows=[]; weight=Fraction(0)
            for p in G:
                g,h=gcd(D[p][0],lt),gcd(D[p][1],ls)
                # quick upper bound via exact modular enumeration, independent of other coordinate.
                a,b=fiber(p,0,g),fiber(p,1,h)
                w=min(a,b); weight+=w
                if weight>=1:break
                rows.append([p,D[p][0],D[p][1],g,h,str(a),str(b),str(w)])
            if weight<1:
                best=(G,weight,rows);break
        if best is None:break
        G,w,rows=best; rounds.append({'group':list(G),'bound':str(w),'rows':rows});active.difference_update(G)
    return {'cutoff':B,'base':C,'base_prime_count':len(core),'new_prime_count':len(ps)-len(core),'rounds':rounds,'unremoved':sorted(active),'safe_added':len(ps)-len(core)-len(active)}

def factor_lcm(core,D,i):
    ans={2:1,3:1}
    for p in core:
        for q,e in factor(D[p][i]).items():ans[q]=max(ans.get(q,0),e)
    return ans

def verify(c):
    ps=primes(c['cutoff']); core=[p for p in ps if p<=c['base']]; active=set(ps)-set(core)
    D={p:periods(p) for p in ps}
    for rd in c['rounds']:
        G=set(rd['group']); assert G and G<=active
        outside=set(core)| (active-G)
        L=[lcm(6,*(D[p][i] for p in outside)) for i in (0,1)]
        total=Fraction(0); rows=[]
        for p in sorted(G):
            g=[gcd(D[p][i],L[i]) for i in (0,1)]
            w=[]
            for i in (0,1):
                m=D[p][i]; seq=D[p][i+2]; cnt={}
                for j,v in enumerate(seq):cnt[j%g[i],v]=cnt.get((j%g[i],v),0)+1
                w.append(Fraction(max(cnt.values()),m//g[i]))
            total+=min(w);rows.append([p,*D[p][:2],*g,*map(str,w),str(min(w))])
        assert total<1 and str(total)==rd['bound'] and rows==rd['rows']
        active-=G
    assert sorted(active)==c['unremoved']
    assert c['safe_added']==len(ps)-len(core)-len(active)
    return True

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--limit',type=int,default=10000);ap.add_argument('--core',type=int,default=2200);ap.add_argument('--out',default='certificate.json');ap.add_argument('--verify',action='store_true');a=ap.parse_args()
    if a.verify:
        c=json.load(open(a.out));assert verify(c)
    else:
        c=solve(a.limit,a.core);json.dump(c,open(a.out,'w'),indent=2);assert verify(c)
    print({k:v for k,v in c.items() if k!='rounds' and k!='unremoved'});print('rounds',len(c['rounds']),'unremoved',len(c['unremoved']));print('first unremoved',c['unremoved'][:40]);print('verified')
