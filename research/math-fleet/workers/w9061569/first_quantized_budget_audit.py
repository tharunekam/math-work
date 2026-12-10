#!/usr/bin/env python3
"""Exact arithmetic and genuine-graph controls for augmented fans.
No finite search claims to settle the asymptotic graph theorem.
"""
from collections import Counter
from itertools import combinations, product
from random import Random
import json
import networkx as nx


def polarity(m):
    q=2**m; poly={1:3,2:7,3:11,4:19}[m]
    def mul(a,b):
        c=0
        while b:
            if b&1:c^=a
            b>>=1;a<<=1
            if a&q:a^=poly
        return c
    pts=[(1,y,z) for y,z in product(range(q),repeat=2)]+[(0,1,z) for z in range(q)]+[(0,0,1)]
    g=nx.Graph();g.add_nodes_from(range(len(pts)))
    for i,j in combinations(range(len(pts)),2):
        a,b,c=(mul(x,y) for x,y in zip(pts[i],pts[j]))
        if a^b^c==0:g.add_edge(i,j)
    return g


def graph_audit(g,c):
    V=set(g); A={x:set(g[x]) for x in V}; d={x:len(A[x]) for x in V}
    if len(V)<2 or any(len(A[x]&A[y])>1 for x,y in combinations(V,2)):return
    L={x:{y for y in V-{x} if not A[x]&A[y]} for x in V}
    c['graphs']+=1;c['irregular']+=len(set(d.values()))>1
    for x in V:
        adjleave=A[x]&L[x]
        assert (len(adjleave)-d[x])%2==0
        c['adjacent_leave_parity']+=1
        if d[x]%2 and len(L[x])==2 and adjleave:
            assert len(adjleave)==1;c['two_leave_odd_controls']+=1
    for h in V:
        Z={x for x in A[h] if d[x]%2 and L[x]=={h}}
        for k in sorted({d[x] for x in A[h] if d[x]%2}):
            J={x for x in Z if d[x]==k};F={x for x in A[h] if d[x]==k and h in L[x]}
            B={x:A[x]-{h} for x in A[h] if d[x]==k}
            if J:
                for x in B.keys()-J:
                    if h not in L[x]:
                        assert len(L[x])>=len(J)
                        c['triangle_budget']+=1
                        for w in J:
                            assert len(B[w]&L[x])>=1
                            assert sum(len(A[y]&B[w]) for y in B[x])==k-2
                            c['triangle_block_counts']+=1
                    if len(J)>len(L[x]):
                        assert h in L[x];c['forced_hub_leave']+=1
                        c['positive_forced_hub_leave']+=len(L[x])>1
            if len(F)<2:continue
            c['augmented_fans']+=1
            W=set().union(*(B[x] for x in F))
            assert sum(len(B[x]) for x in F)==len(W) and not W&({h}|A[h])
            for x in F:
                X=L[x]-({h}|A[h])
                bad=set().union(*(A[z] for z in X)) if X else set()
                for w in F-{x}:
                    for y in B[w]:
                        assert len(L[y]&B[x])==k-d[y]+len((A[y]-{w})&L[x])
                        c['exact_augmented_leave']+=1
                        c['positive_exception_terms']+=bool((A[y]-{w})&L[x])
                U={y for y in W if d[y]==k-1}
                for a,b in combinations(B[x]&U,2):
                    common=L[a]&L[b]&U
                    assert common<=bad
                    c['bounded_overlap']+=1;c['positive_common_leave']+=bool(common)


def main():
    c=Counter();rng=Random(552221)
    for g in nx.graph_atlas_g():graph_audit(g,c)
    for m in (1,2,3,4):
        g=polarity(m);graph_audit(g,c)
        edges=sorted(g.edges());rng.shuffle(edges)
        for e in edges[:(12 if m<4 else 4)]:
            H=g.copy();H.remove_edge(*e);graph_audit(H,c)
    for a in list(range(100,502,2))+[1000,10000,10**6]:
        u=a*a;r=u*u-2*u;t=2*r+2*u;b=2*r+u;s=1+t+t*b+u;K=r+u
        Q=lambda w:t*(t+1)+t*w*w+(2*(s-1)-2*t*t-3*t)*w
        assert s%2==1 and 1<=s<=t*t+1 and Q(u)==2*r*(r+1)+2*u
        assert r*(2*u+r-1)>2*u
        assert r*r+(2*u-9)*r+2*u+2>2*u and 2*r*u>2*u
        assert (b-u+1)*u+Q(u)-t*K+u*(t-2)==2*r+u
        assert 4*a*u+4*a*a<r and (26*a+2)*u-1<r+u-a
        c['parameter_certificates']+=1
        for j in (-u,-100,-2,-1,0,1,2,100,u):
            w=u+j;gap=2*Q(w)-(t-2*w)*(t-2*w+2)
            assert gap==4*u+2*(t-2)*j*(j+1)-4*(u-2)*j
            assert gap>=4*u and (gap==4*u)==(j==0)
            c['gap_checks']+=1
        for k in (-a,-a+1,-1,0):
            lower=K*(r+2*u+k)-u*(r+k)+r*r-k*k
            upper=(r+k+1)*(2*r+2*u)
            assert lower-upper==2*u-k*(k+u*u)>=2*u
            c['comparison_checks']+=1
            for n in (u,u+1,u+a):
                diag=n*n+r+u+k-n
                value=K*(r+u+k)+u*(K+u*(-r+k)-(r+u+k-n))
                assert value+(r-k)*diag>=lower
                c['second_order_lower']+=1
    for p,z,eta in product(range(1,51),range(0,51),(0,1)):
        h=2*p*z*(z-eta)-(2*p-1)*z*(z-1)
        assert h==z*(z-1)+2*p*z*(1-eta)>=0
        if z>0 and (z,eta)!=(1,1):assert h>=2
        c['high_defect_checks']+=1
    for f in range(-10000,10001):
        assert 2*max(-f,0)+max(f,0)**2-max(f,0)<=f*(f-1)
        c['joint_pointwise']+=1
    for _ in range(10000):
        f=[rng.randrange(-5,6) for _ in range(rng.randrange(1,21))]
        S=sum(f);N=sum(max(-x,0) for x in f);H=sum(x*(x-1) for x in f if x>=0)
        E=sum(x*(x-1) for x in f);u=E//2;a=max(1,-min(f))+rng.randrange(0,20)
        assert 2*N+H<=E
        p=[rng.randrange(0,a+x+1) for x in f]
        T=sum(x*y for x,y in zip(f,p))
        assert T<=(a+1)*(S+N)+H<=(a+1)*(S+u)
        c['joint_weighted_checks']+=1;c['tight_weighted']+=T==(a+1)*(S+u)
    assert c['positive_forced_hub_leave']>0 and c['positive_exception_terms']>0
    print(json.dumps({'all_passed':True,'counts':dict(c)},sort_keys=True,indent=2))

if __name__=='__main__':main()
