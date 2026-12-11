#!/usr/bin/env python3
"""Exact directional-leave affine-fiber census and cyclotomic norm filter.
No graph-order nonexistence is claimed. Requires SymPy only for arithmetic sieve.
"""
from itertools import product, combinations
from collections import Counter
import json
from sympy import primerange, factorint, n_order


def census(p,a):
    q=p**a
    vs=list(product(range(p),repeat=a)); idx={x:i for i,x in enumerate(vs)}
    add=[[idx[tuple((u+v)%p for u,v in zip(x,y))] for y in vs] for x in vs]
    sub=[[idx[tuple((u-v)%p for u,v in zip(x,y))] for y in vs] for x in vs]
    B=[[-1]*q for _ in range(q)]
    plus=[1<<i for i in range(q)]; minus=plus.copy()
    for i in range(q): B[i][i]=0
    edges=list(combinations(range(q),2)); nodes=rows=good=checks=0; witnesses=[]
    # Each vector is one nontrivial additive character, with formal exponent in F_p.
    chars=[[sum(u*v for u,v in zip(x,y))%p for y in vs] for x in vs[1:]]
    def verify_graph():
        nonlocal checks
        N=[set() for _ in range(q*q)]
        for i,j in edges:
            for t in range(q):
                u=sub[B[i][j]][t]; v=i*q+t; w=j*q+u
                N[v].add(w); N[w].add(v)
        assert all(len(n)==q-1 for n in N)
        for v,w in combinations(range(q*q),2):
            i,t=divmod(v,q); j,u=divmod(w,q)
            leave=i==j or add[i][t]==add[j][u] or sub[i][t]==sub[j][u]
            assert len(N[v]&N[w])==int(not leave)
            checks+=1
        # M has zero diagonal and off-diagonal chi(b_ij).  Exact character identities
        # are checked as coefficient vectors modulo 1+X+...+X^(p-1).
        for c in chars:
            for i in range(q):
                for j in range(q):
                    co=[0]*p
                    for h in range(q):
                        if h!=i and h!=j: co[(c[B[i][h]]-c[B[j][h]])%p]+=1
                    if i==j: co[0]-=q+1
                    co[(c[j]-c[i])%p]+=1
                    co[(c[i]-c[j])%p]+=1
                    assert len(set(co))==1
    def rec(k):
        nonlocal nodes,rows,good
        nodes+=1
        if k==len(edges):
            rows+=1
            for i,j in edges:
                d=sub[j][i]; nd=sub[i][j]
                got=[sub[B[i][h]][B[j][h]] for h in range(q) if h not in (i,j)]
                if len(set(got))!=q-2 or d in got or nd in got: return
            good+=1; verify_graph(); witnesses.append([r.copy() for r in B]); return
        i,j=edges[k]
        for b in range(q):
            x=1<<add[j][b];y=1<<sub[j][b];z=1<<add[i][b];w=1<<sub[i][b]
            if plus[i]&x or minus[i]&y or plus[j]&z or minus[j]&w:continue
            plus[i]^=x;minus[i]^=y;plus[j]^=z;minus[j]^=w;B[i][j]=B[j][i]=b
            rec(k+1)
            plus[i]^=x;minus[i]^=y;plus[j]^=z;minus[j]^=w;B[i][j]=B[j][i]=-1
    rec(0)
    return dict(p=p,a=a,q=q,nodes=nodes,row_candidates=rows,graphs=good,pair_checks=checks,witnesses=witnesses)


def sieve(bound=10000):
    total=0; excluded=0; newly=0; examples=[]; reasons=Counter()
    for p0 in primerange(3,bound+1):
        p=int(p0); q=p
        while q<=bound:
            if q>=5:
                total+=1
                fac={int(l):int(e) for l,e in factorint(q+1).items()}
                old=q%4==1 and any(l%4==3 and e%2 for l,e in fac.items())
                bad=[l for l,e in fac.items() if e%2 and int(n_order(l,p))%2==0]
                if bad:
                    excluded+=1
                    for l in bad: reasons[l]+=1
                    if not old:
                        newly+=1
                        if len(examples)<30: examples.append([q,p,bad])
            q*=p
    return dict(bound=bound,fields=total,cyclotomic_excluded=excluded,excluded_not_by_prior_odd_prime_test=newly,first_examples=examples,most_frequent_obstructing_primes=reasons.most_common(10))

if __name__=='__main__':
    print(json.dumps(dict(census=[census(p,a) for p,a in [(3,1),(5,1),(7,1),(3,2)]],sieve=sieve()),indent=2))
