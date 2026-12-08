#!/usr/bin/env python3
# Research-only independent exact arithmetic; no Lean checker.
from itertools import product, combinations
from math import isqrt, gcd, prod, lcm
from collections import defaultdict
from functools import cache
import json

def prime(p):
    return p >= 2 and all(p % k for k in range(2, isqrt(p)+1))

@cache
def factor(p):
    for y in range(2, isqrt(p)+1, 2):
        x=isqrt(p-y*y)
        if x*x+y*y==p and x%2:
            return x,y
    raise ValueError(p)

def block(lo,count):
    out=[]
    for p in range(lo,2*lo+1):
        if p%4==1 and prime(p):
            out.append(p)
            if len(out)==count: return out
    raise ValueError((lo,count))

def mul(a,b):
    x,y=a; z,w=b
    return x*z-y*w,x*w+y*z

def conj(a): return a[0],-a[1]
def norm(a): return a[0]**2+a[1]**2

def ratio(r,p,root,sign):
    x,y=factor(r); y*=sign
    return (x-root*y)*pow((x+root*y)%p,-1,p)%p

def local_tests():
    tests=pair_checks=0; three=None; wide=None
    for lo in [10,25,50,100,250,500,1000,3000]:
        P=[p for p in range(lo,2*lo+1) if p%4==1 and prime(p)]
        for p in P:
            x,y=factor(p); root=-x*pow(y,-1,p)%p
            R={(r,s):ratio(r,p,root,s) for r in P if r!=p for s in (-1,1)}
            assert len(set(R.values()))==len(R) and 1 not in R.values()
            tests+=len(R)
            for (r,s),v in R.items():
                assert R[r,-s]*v%p==1
            # Both roots; determinant witness for each pair of distinct signed factors.
            for (r,s),(t,u) in combinations(R,2):
                a,b=factor(r); c,d=factor(t); b*=s; d*=u
                det=a*d-b*c
                assert det%2==0 and abs(det)<2*p and det%p!=0
                assert R[r,s]!=R[t,u]
                pair_checks+=1
            if three is None:
                vals=defaultdict(list)
                for key,v in R.items(): vals[v].append(key)
                for (r,s),(t,u) in combinations(R,2):
                    if r==t: continue
                    inv=pow(R[r,s]*R[t,u]%p,-1,p)
                    for z,v in vals.get(inv,[]):
                        if z not in (r,t):
                            three={'p':p,'block':lo,'factors':[[r,s],[t,u],[z,v]],'ratios':[R[r,s],R[t,u],R[z,v]]}; break
                    if three: break
    for p in [5,13,17,29,37]:
        x,y=factor(p); root=-x*pow(y,-1,p)%p; seen={}
        for r in [r for r in range(5,300) if r%4==1 and prime(r) and r!=p]:
            v=ratio(r,p,root,1)
            if v in seen:
                wide={'p':p,'r':seen[v],'s':r,'ratio':v}; break
            seen[v]=r
        if wide: break
    return dict(ratio_entries=tests,distinct_pair_checks=pair_checks,three_flip_collision=three,noncomparable_collision=wide)

def make_masks(blocks,h,ts,fs,mode,u):
    q=prod(p for P in blocks for p in P)
    weights=[lcm(*ts)//t for t in ts]; W=sum(t*w for t,w in zip(ts,weights))
    result=[]
    for color in (0,1):
        words=[]
        for g in range(h):
            groups=[P[g*t:(g+1)*t] for P,t in zip(blocks,ts)]
            choices=[list(combinations(range(t),f)) for t,f in zip(ts,fs)]
            for idx in product(*(range(len(v)) for v in choices)):
                if mode=='sync' and any(i!=idx[0]%len(choices[j]) for j,i in enumerate(idx)): continue
                if mode=='sum' and sum(idx)%2: continue
                D=(1,0); oriented={}; index={}
                for j,G in enumerate(groups):
                    flipped=set(choices[j][idx[j]])
                    for l,p in enumerate(G):
                        s=(1 if color==0 else -1)*(-1 if l in flipped else 1)
                        x,y=factor(p); D=mul(D,(x,s*y)); oriented[p]=s; index[p]=j
                z=conj(D); Q=q//norm(D); assert q%norm(D)==0
                z=(z[0]*Q,z[1]*Q)
                z=(u*z[0],u*z[1]) if color==0 else (-z[1],z[0])
                words.append((g,idx,z,oriented,index))
        result.append(words)
    A,B=result
    assert len(A)==len(B) and len({x[2] for x in A+B})==len(A)+len(B)
    return q,W,weights,A,B

def scope(h,ts,fs,mode,u):
    blocks=[block(lo,h*t) for lo,t in zip([500,10000,200000],ts)]
    q,W,weights,A,B=make_masks(blocks,h,ts,fs,mode,u)
    n=len(A); palette=set(); G=0; O=H=C=bad=checks=0; maxpin=0; erasures=0; energy=0
    allp={p:j for j,P in enumerate(blocks) for p in P}
    for ga,ia,a,SA,ja in A:
        low={}; seen=defaultdict(int)
        for gb,ib,b,SB,jb in B:
            L=norm((a[0]-b[0],a[1]-b[1])); assert L>0
            palette.add(L); G=gcd(G,L); seen[L]+=1
            e=0; vis=set()
            for p in SA.keys()|SB.keys():
                w=weights[allp[p]]
                if p in SA and p in SB:
                    O+=w; same=SA[p]==SB[p]; H+=w*same; e+=w*same
                    assert (L%p==0)==same
                    if not same: vis.add(p)
                elif p in SB:
                    assert L%p==0
                    er=(L%(p*p)==0); C+=w*er; e+=w*er; erasures+=er
                    if not er: vis.add(p)
                else:
                    assert L%p==0
                checks+=1
            assert e==W-sum(weights[allp[p]] for p in vis)
            if L in low: assert low[L][0]==e and (e>=W or low[L][1]==gb)
            else: low[L]=(e,gb)
            bad+=e>=W
        maxpin=max(maxpin,max(seen.values())); energy+=sum(x*x for x in seen.values())
    assert 2*len(palette)*n>=n*n-bad
    assert bad*W<=H+C
    assert all(G%p for p in allp)
    if mode=='full':
        # Exact rational checks without floating point; d=W in diagonal support code.
        den=min(max(f,t-f)+1 for t,f in zip(ts,fs))
        assert C*den<=n*n*W-O
        for p in allp: assert q%p==0
        if all(f==1 for f in fs):
            # Bound H by max_j 2(t-1)/t^2 times O, using integer fractions.
            from fractions import Fraction
            beta=max(Fraction(2*(t-1),t*t) for t in ts)
            assert H<=beta*O
    return dict(h=h,ts=ts,fs=fs,mode=mode,u=u,n=n,K=len(palette),gcd=str(G),O=O,H=H,C=C,bad=bad,weight=W,checks=checks,erasures=erasures,maxpin=maxpin,pinned_energy=energy,pairs=n*n)

def main():
    configs=[]
    for h,ts,fs,mode in [(3,[3,4],[1,1],'full'),(5,[5,5],[1,1],'full'),(3,[5,5,5],[1,1,1],'full'),(4,[3,4,5],[1,1,1],'full'),(3,[4,4],[2,2],'full'),(5,[5,5,5],[1,1,1],'sync'),(5,[4,4,4],[1,1,1],'sum')]:
        for u in (1,3,7): configs.append(scope(h,ts,fs,mode,u))
    return dict(local=local_tests(),scopes=configs)
if __name__=='__main__': print(json.dumps(main(),indent=2))
