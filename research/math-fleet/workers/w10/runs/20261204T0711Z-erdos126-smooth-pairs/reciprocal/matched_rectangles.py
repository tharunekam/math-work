"""Bounded rational positive witnesses for the reciprocal-matching criterion, excluding integer vertices."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import gcd,lcm
from collections import Counter
from pathlib import Path
import json,time

def smooth_set(y,H):
    s=bytearray([0])*(H+1);s[1]=1
    for p in (2,3,5,7,11,13,17,19,23,29):
        if p>y:break
        for n in range(p,H+1,p):s[n]|=s[n//p]
    return s

def run(y,H):
    primes=[p for p in (2,3,5,7,11,13,17,19,23,29) if p<=y]
    S=smooth_set(y,2*H)
    @lru_cache(maxsize=2048)
    def is_smooth(n):
        for p in primes:
            while n%p==0:n//=p
        return n==1
    vals=[i for i in range(1,H+1) if S[i]]
    candidates=[]
    for j,v in enumerate(vals):
        for u in vals[:j]:
            if not (gcd(u,v)==1 and S[v-u] and S[v+u]):continue
            if (v+u)%(v-u)==0:continue
            candidates.append((u,v))
    N=len(candidates);neighbors=[0]*N
    for i,(u,v) in enumerate(candidates):
        for j in range(i):
            U,V=candidates[j]
            if is_smooth(v*V-u*U):
                neighbors[i]|=1<<j;neighbors[j]|=1<<i
    def verts(mask):
        while mask:
            bit=mask&-mask;yield bit.bit_length()-1;mask^=bit
    best=[]
    for i in sorted(range(N),key=lambda p:neighbors[p].bit_count(),reverse=True):
        pending=neighbors[i];choice=[i]
        while pending:
            j=max(verts(pending),key=lambda u:((neighbors[u]&pending).bit_count(),neighbors[u].bit_count(),-u))
            choice.append(j);pending&=neighbors[j]
        if len(best)<len(choice):best=choice
    W=sorted((Q(*candidates[i]) for i in best));T=lcm(*[j for q in W for j in (q.numerator,q.denominator)])
    U=[T/q-T for q in W];V=[T-T*q for q in W]
    assert all(z.denominator==1 and z>0 for z in U+V)
    U=list(map(int,U));V=list(map(int,V))
    for a in U:
        for b in V:assert is_smooth(a+b)
    X=[(1+q)/(1-q) for q in W];L=lcm(*[q.denominator for q in X])
    A=[int(L*q) for q in X];G=gcd(*A);A=sorted(n//G for n in A)
    assert all(is_smooth(a+b) for a,b in combinations(A,2)) and all(is_smooth(a) for a in A)
    matchmax=max(Counter(a-b for a in U for b in V).values())
    return dict(smooth_cutoff=y,support=primes,component_height=H,nonintegral_candidates=N,edges=sum(z.bit_count() for z in neighbors)//2,clique_size=len(A),primitive_A=A,q_parameters=list(map(str,W)),T=T,U=U,V=V,maximum_translate_overlap=matchmax,scope='Deterministic greedy lower bound only. All distinct pair products and the full positive matched rectangle were checked by trial division.')
if __name__=='__main__':
    st=time.monotonic()
    d=[run(p,4000) for p in (7,11,13,17,19)]
    out=dict(rows=d,seconds=round(time.monotonic()-st,4))
    Path(__file__).with_name('matched-rectangles.json').write_text(json.dumps(out,indent=2)+'\n')
    print([(r['smooth_cutoff'],r['nonintegral_candidates'],r['clique_size'],r['maximum_translate_overlap']) for r in d],out['seconds'])
