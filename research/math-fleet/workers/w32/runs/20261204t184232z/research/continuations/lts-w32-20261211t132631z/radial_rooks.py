#!/usr/bin/env python3
"""Exact balanced variable-radial Gaussian monomial masks. Research only."""
from itertools import product, combinations
from math import isqrt, gcd, comb
import json, sys

def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def norm(a): return a[0]*a[0]+a[1]*a[1]
def prime(p): return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def factor(p):
    assert prime(p) and p%4==1
    for x in range(1,isqrt(p)+1,2):
        y=isqrt(p-x*x)
        if x*x+y*y==p and y%2==0:return x,y
    raise ValueError(p)

def groups(R,S):
    P=R+S; m=len(R); r=len(P); out={}
    for a,b in product(range(m),range(len(S))):
        full={a,m+b}; active=[j for j in range(r) if j not in full]; arr=[]
        for bits in product((-1,1),repeat=len(active)):
            sig=[0]*r
            for j,v in zip(active,bits):sig[j]=v
            z=(1,0)
            for j,(p,v) in enumerate(zip(P,sig)):
                x,y=factor(p)
                z=mul(z,(p,0) if v==0 else (x,v*y))
            assert z[0]%2==1 and z[1]%2==0
            arr.append((z,tuple(sig)))
        out[(a,b)]=arr
    return out

def allowed(C): return len({a for a,b in C})>1 and len({b for a,b in C})>1

def formal(C,k):
    t=len(C); bad=sum(a!=c and b!=d for (a,b),(c,d) in combinations(C,2))
    good=comb(t,2)-bad
    return t*(3**k+1)//2+good*2*3**(k-1)+bad*8*3**(k-2),bad

def pair_pal(G):
    types=list(G); pal={}; collisions=0; comparisons=0
    for i,u in enumerate(types):
        for v in types[i:]:
            norms=set(); keys={}; rev={}
            for (x,y),s in G[u]:
                for (z,w),t in G[v]:
                    q=((x+z)**2+(y+w)**2)//4
                    delta=tuple(a-b for a,b in zip(s,t)); key=min(delta,tuple(-a for a in delta))
                    if key in keys:assert keys[key]==q
                    else:keys[key]=q
                    norms.add(q); comparisons+=1
            h=sum(a!=b for a,b in zip(u,v)); k=len(G[u][0][1])-2
            target=(3**k+1)//2 if h==0 else 2**(2*h-1)*3**(k-h)
            assert len(keys)==target
            pal[u,v]=norms; collisions+=target-len(norms)
    return pal,comparisons,collisions

def union(C,pal):
    z=set()
    for i,u in enumerate(C):
        for v in C[i:]:z.update(pal[u,v])
    return z

def detail(R,S,G,C,pal):
    P=R+S; Q=1
    for p in P:Q*=p
    points=[x for t in C for x in G[t]]; n=len(points)
    A=[((x-1)//2,y//2) for (x,y),s in points]; B=[((-x-1)//2,-y//2) for (x,y),s in points]
    assert len(set(A))==len(set(B))==n and set(A).isdisjoint(B)
    actual=set(); control=set(); g=0; gc=0; checks=0; rational=[set() for _ in P]; support=[set() for _ in P]; mixed=0
    for ((x,y),a), aa in zip(points,A):
        for ((z,w),b),bb in zip(points,B):
            # Independent expanded dot-product replay on normalized coordinates.
            d=norm(aa)+norm(bb)-2*(aa[0]*bb[0]+aa[1]*bb[1])
            assert d>0
            actual.add(d); g=gcd(g,d)
            # B=iA: norm of raw difference / 2, equivalent by Gaussian similarity.
            e=((x+w)**2+(y-z)**2)//2
            control.add(e); gc=gcd(gc,e)
            assert e>0
            covered=[]
            for j,p in enumerate(P):
                expected=not (a[j]*b[j]==-1)
                assert (d%p==0)==expected and (e%p==0)==expected
                support[j].add(expected); covered.append(expected)
                rational[j].add((aa[0]-bb[0])%p==0 and (aa[1]-bb[1])%p==0)
                checks+=2
            assert any(covered[:len(R)]) and any(covered[len(R):]); mixed+=1
    assert actual==union(C,pal) and g==gc==1
    assert all(len(s)==2 for s in support)
    radius2=max(map(norm,A+B)); assert radius2<Q**4
    F,bad=formal(C,len(P)-2)
    assert len(actual)<=F and len(control)<=2*F-len(C)
    return {'C':C,'n':n,'K':len(actual),'quarter_turn_K':len(control),'formal':F,'quarter_turn_formal':2*F-len(C),'nonaligned':bad,'gcd':g,'control_gcd':gc,'support_checks':checks,'mixed_pairs':mixed,'rational_variable_slots':sum(len(s)==2 for s in rational),'radius2':str(radius2),'Q':str(Q),'radius_over_period':radius2**0.5/Q**2}

def run(R,S,ts):
    G=groups(R,S); types=list(G); k=len(R)+len(S)-2; pal,pairs,intra=pair_pal(G); rows=[]; tests=0
    for t in ts:
        best=None; worst=None; fmin=None; fmax=None; counts={}; opt_actual_count=0; opt_formal_count=0
        for C in combinations(types,t):
            if not allowed(C):continue
            F,bad=formal(C,k); U=union(C,pal); K=len(U); tests+=1
            counts[(F,K)]=counts.get((F,K),0)+1
            if best is None or (K,F,C)<best:best=(K,F,C)
            if worst is None or (K,F,C)>worst:worst=(K,F,C)
            if fmin is None or F<fmin:fmin=F
            if fmax is None or F>fmax:fmax=F
        for (F,K),count in counts.items():
            if K==best[0]:opt_actual_count+=count
            if F==fmin:opt_formal_count+=count
        if 3<=t<=max(len(R),len(S))+1:
            expected=t*(3**k+1)//2+comb(t,2)*2*3**(k-1)+(t-2)*(8*3**(k-2)-2*3**(k-1))
            assert fmin==expected
        scopes=[detail(R,S,G,best[2],pal)]
        if worst[2]!=best[2]:scopes.append(detail(R,S,G,worst[2],pal))
        rows.append({'t':t,'families':sum(counts.values()),'formal_min':fmin,'formal_max':fmax,'actual_min':best[0],'actual_max':worst[0],'actual_minimizers':opt_actual_count,'formal_minimizers':opt_formal_count,'joint_histogram':[[F,K,v] for (F,K),v in sorted(counts.items())],'scopes':scopes})
    whole=detail(R,S,G,tuple(types),pal)
    return {'R':R,'S':S,'pair_palette_checks':pairs,'within_typepair_extra_collisions':intra,'family_tests':tests,'rows':rows,'full':whole}

if __name__=='__main__':
    cases=[([5,13,17],[29,37,41],[3,4]),([5,13,17],[1009,1013,1021],[3,4]),([5,13,17,29],[37,41,53,61],[3,4,5]),([5,13,17,29],[1009,1013,1021,1033],[3,4,5])]
    result=[run(*case) for case in cases]
    print(json.dumps(result,indent=2))
