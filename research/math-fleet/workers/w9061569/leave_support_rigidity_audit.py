#!/usr/bin/env python3
"""Exact integer regression for W9061569 leave-support rigidity."""
import json
from collections import Counter
from itertools import combinations
import networkx as nx

COUNTS = Counter()
EXAMPLES = []

def pair_energy(vals):
    return len(vals)*sum(x*x for x in vals)-sum(vals)**2

def audit(rows, label):
    n=len(rows); g=[x.bit_count() for x in rows]; d=min(g); D=max(g)
    ell=[0]*n
    for i,j in combinations(range(n),2):
        c=(rows[i]&rows[j]).bit_count()
        if c>1: return False
        if c==0: ell[i]+=1; ell[j]+=1
    COUNTS['graphs']+=1
    if d<2 or d==D: return True
    COUNTS['irregular_min2']+=1
    K=n-2-d*(d-2); W=pair_energy(g); coeff=(sum(g)-n)**2-n*n*K
    for l0 in sorted(set(ell)):
        U=[i for i in range(n) if ell[i]==l0]; u=len(U); m=n-u
        H=Counter(g[i] for i in U); g0=min(H,key=lambda j:(-H[j],j)); minority=u-H[g0]
        WU=pair_energy([g[i] for i in U]); WB=W-WU
        assert u*minority<=2*WU and WB<=m*n*(D-d)**2
        assert coeff*WU<=n*n*K*WB
        if coeff>=0:
            assert coeff*u*minority<=2*n*n*K*m*n*(D-d)**2
            COUNTS['positive_majority_budget']+=1
        S=[i for i in range(n) if g[i]!=g0]; s=len(S)
        assert s<=m+minority
        P=[i for i in S if g[i]>g0]; Q=[i for i in S if g[i]<g0]
        if len(P)<len(Q): P,Q=Q,P
        p,q=len(P),len(Q)
        pm=sum(1<<i for i in P); qm=sum(1<<i for i in Q)
        a=[(row&pm).bit_count() for row in rows]; b=[(row&qm).bit_count() for row in rows]
        c=[x+y for x,y in zip(a,b)]; T=sum(c)
        base=n-1-g0*(g0-1)
        for i in range(n):
            if g[i]==g0:
                assert ell[i]==base-sum(g[j]-g0 for j in S if rows[i]>>j&1)
        assert sum(x*y for x,y in zip(a,b))<=p*q
        pure=[i for i in range(n) if a[i]>0 and b[i]==0]
        tp=sum(a[i] for i in pure); R=len(pure)
        assert tp>=p*(d-q)
        assert tp*tp<=R*(tp+p*(p-1))
        if q<d and p:
            assert p*(d-q)**2<=R*(d-q+p-1)
            COUNTS['pure_sign_budget']+=1
        unique=sum(x==1 for x in c)
        assert s*d<=T<=unique+sum(x*(x-1) for x in c)
        assert sum(x*(x-1) for x in c)<=s*(s-1)
        if l0==base:
            assert R<=m+s and unique<=m+s
            assert m>=s*(d-s)
            COUNTS['baseline_support']+=1
            if q<d and p: assert p*(d-q)**2<=(m+s)*(d-q+p-1)
            if s==1:
                assert m==g[S[0]]+1
                COUNTS['single_exception_exact']+=1
        else:
            good=[i for i in U if g[i]==g0]
            assert all(c[i]>=1 for i in good)
            h=base-l0; E=T-len(good)
            wrong=sum(g[i]-g0!=h for i in S)
            assert d*wrong<=2*E<=2*(s*(D+1)+m-n)
            assert s*(D+1)>=n-m
            COUNTS['cover_budget']+=1
            if wrong: COUNTS['positive_wrong_gap']+=1
        if n>m+s*(D+1): assert l0==base
        # Test the explicit theorem with the smallest positive integral B.
        B=max(1,(n-d*d+d-1)//d)
        Qcap=8*(B+2)*(B+1)**2
        if d>=2*(B+4):
            assert m>d-Qcap-B-4
            COUNTS['explicit_threshold']+=1
        if label.startswith('GF') and m==min(n-ell.count(x) for x in set(ell)):
            EXAMPLES.append(dict(label=label,N=n,d=d,D=D,m=m,g0=g0,l0=l0,base=base,s=s,wrong_gap=wrong if l0!=base else None,degree_histogram=dict(sorted(Counter(g).items())),leave_histogram=dict(sorted(Counter(ell).items()))))
    return True

def gf2_polarity(q,poly):
    def mul(a,b):
        r=0
        while b:
            if b&1: r^=a
            b>>=1; a<<=1
            if a&q: a^=poly
        return r
    points=[(1,a,b) for a in range(q) for b in range(q)]+[(0,1,b) for b in range(q)]+[(0,0,1)]
    rows=[0]*len(points)
    for i,x in enumerate(points):
        for j in range(i+1,len(points)):
            y=points[j]
            if mul(x[0],y[0])^mul(x[1],y[1])^mul(x[2],y[2])==0:
                rows[i]|=1<<j; rows[j]|=1<<i
    assert sorted(set(r.bit_count() for r in rows))==[q,q+1]
    return rows

def main():
    for graph in nx.graph_atlas_g():
        if not len(graph): continue
        rows=[sum(1<<j for j in graph[i]) for i in range(len(graph))]
        audit(rows,'atlas')
    for q,poly in [(2,0b11),(4,0b111),(8,0b1011),(16,0b10011),(32,0b100101)]:
        assert audit(gf2_polarity(q,poly),f'GF({q})')
    # Explicit nonvacuous synthetic scalar cases at large d, independent of graph controls.
    for d in [1000,10000,100000]:
        for s in [1,2,3,d//2,d-2]:
            assert s*(d-s)>=d-1
            COUNTS['threshold_scalar']+=1
    print(json.dumps({'counts':dict(sorted(COUNTS.items())), 'polarity_controls':EXAMPLES,'passed':True},sort_keys=True,indent=2))
if __name__=='__main__': main()
