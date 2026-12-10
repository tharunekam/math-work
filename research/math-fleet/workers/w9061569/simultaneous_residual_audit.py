#!/usr/bin/env python3
"""Exact regression/certification for simultaneous energy-two residuals."""
from itertools import combinations, product
from math import isqrt
import json
import numpy as np
import networkx as nx
import sympy as sp

R = np.array([[0,1,0,0,-1,0],[1,-1,0,0,0,0],[-1,0,1,1,0,-1],
              [0,0,-1,1,0,0],[0,0,0,0,1,-1]],dtype=np.int64)
H = R.T @ R

def template(six):
    # Each endpoint is (cell, added-partner cell). Consecutive endpoints
    # are joined by a removed edge. A cross removed edge is last.
    G=(H if six is True else (np.array([[2,-1,0,-1],[-1,2,-1,0],[0,-1,2,-1],[-1,0,-1,2]],dtype=np.int64) if six==4 else np.array([[2,-2],[-2,2]],dtype=np.int64)))
    ends=[]
    for i in range(len(G)):
        targets=[j for j in range(len(G)) for _ in range(max(0,-int(G[i,j])))]
        if six is True and i in (0,5): targets.remove(1 if i==0 else 4)
        assert len(targets)==2
        ends.extend((i,j) for j in targets)
    if six is True: ends.extend(((0,1),(5,4)))
    add=[]
    for i in range(len(G)):
        for j in range(i+1,len(G)):
            a=[v for v,e in enumerate(ends) if e==(i,j)]
            b=[v for v,e in enumerate(ends) if e==(j,i)]
            assert len(a)==len(b)
            add+=list(zip(a,b))
    assert sorted(v for e in add for v in e)==list(range(len(ends)))
    calc=np.zeros_like(G)
    for a,b in zip(range(0,len(ends),2),range(1,len(ends),2)):
        i,j=ends[a][0],ends[b][0]; calc[i,j]+=1;calc[j,i]+=1
    for a,b in add:
        i,j=ends[a][0],ends[b][0];calc[i,j]-=1;calc[j,i]-=1
    assert np.array_equal(calc,G)
    return G,ends,add

def pure_certificate(six):
    G,ends,_=template(six); checks=0; mins={}; max_neg=0
    for v in product((0,1),repeat=len(G)):
        base=int(np.array(v)@G@np.array(v))
        for sign in (-1,1):
            neg=[a for a,(i,j) in enumerate(ends)
                 if v[i]==int(sign==-1) and sign*(v[ends[a^1][0]]-v[j])==-1]
            max_neg=max(max_neg,len(neg))
            for p in range(len(neg)+1):
                for ss in combinations(neg,p):
                    es=sum(ends[a][0]!=ends[b][0] or a^1==b for a,b in combinations(ss,2))
                    value=base-2*p+2*es
                    assert value>=0
                    mins[str(sum(v))]=min(mins.get(str(sum(v)),value),value);checks+=1
    return dict(checks=checks,min_by_majority_size=mins,max_negative_endpoints=max_neg)

def candidate(b,t,first=6):
    k=b-t; assert k>=first and k%2==0 and sp.isprime(b)
    # Fibers are field elements 1,...,k. Leave shifts for i<j.
    def leave(i,y,j,z):
        if i==j:return y!=z
        return (z-y)%b in {(a*(i+1)*(j+1)*(j-i))%b for a in range(1,t+1)}
    groups=[list(range(first))]+[list(range(i,i+2)) for i in range(first,k,2)]
    records=[]; used=set()
    for group in groups:
        G,ends,add=template(True if len(group)==6 else (4 if len(group)==4 else False)); chosen=[]
        for a in range(0,len(ends),2):
            i,j=group[ends[a][0]],group[ends[a+1][0]]
            delta=1 if i==j else ((i+1)*(j+1)*(j-i))%b
            for y in range(b):
                z=(y+delta)%b; pair=[(i,y),(j,z)]
                if all(x not in chosen for x in pair) and all(not leave(*x,*o) for x in pair for o in chosen if x[0]!=o[0]):break
            else:raise AssertionError('greedy failure')
            assert leave(*pair[0],*pair[1]);chosen+=pair
        assert len(set(chosen))==len(chosen)
        assert not used.intersection(chosen);used.update(chosen)
        removed={frozenset((chosen[a],chosen[a+1])) for a in range(0,len(ends),2)}
        inserted={frozenset((chosen[a],chosen[d])) for a,d in add}
        assert all(not leave(*tuple(e)[0],*tuple(e)[1]) for e in inserted)
        assert not removed & inserted
        for x,y in combinations(chosen,2):
            if x[0]!=y[0]: assert not (frozenset((x,y)) not in removed and leave(*x,*y))
        # Every touched row receives +1 and -1. Its correction row image
        # on fiber indicators is the difference of two unit vectors.
        A=np.zeros((len(chosen),len(group)),dtype=np.int64)
        for a,(i,j) in enumerate(ends):
            A[a,ends[a^1][0]]+=1;A[a,j]-=1
        aggregate=np.zeros_like(G)
        for a,(i,j) in enumerate(ends):aggregate[i]+=A[a]
        assert np.array_equal(aggregate,G)
        records.append(dict(group=group,removed=[list(chosen[a:a+2]) for a in range(0,len(ends),2)],added=[[chosen[a],chosen[d]] for a,d in add]))
    return dict(b=b,k=k,N=b*k,first_size=first,groups=len(groups),touched=len(used),first_group=records[0])

def graph_controls():
    graphs=checks=roots=stars=0
    for graph in nx.graph_atlas_g():
        n=len(graph)
        if n<2:continue
        A=nx.to_numpy_array(graph,dtype=np.int64);P=A@A
        if np.max(P-np.diag(np.diag(P)))>1:continue
        graphs+=1
        W=np.array(list(product((-1,0,1),repeat=n)),dtype=np.int64)
        g=A.sum(axis=1); totals=W@g; W=W[totals%n==0];q=W@g//n
        Z=W@A-q[:,None];E=(Z*Z).sum(axis=1)
        Z=np.unique(Z[E==2],axis=0);roots+=len(Z)
        for z in Z:
            assert sorted(z[z!=0])==[-1,1]
            near=Z[np.abs(Z@z)==1]
            # Orthogonal neighbors have disjoint supports. Three cannot meet z.
            for a,b in combinations(near,2):
                if a@b==0:
                    stars+=1
                    assert not np.any((near@a==0)&(near@b==0))
                checks+=1
    return dict(graphs=graphs,distinct_residuals=roots,neighbor_pair_checks=checks,sharp_two_neighbor_stars=stars)

def partition_controls():
    """All set partitions on regular atlas graphs; exact budget and cycles."""
    def partitions(n):
        def rec(labels,m):
            if len(labels)==n:
                yield labels;return
            for j in range(m+2):yield from rec(labels+[j],max(m,j))
        yield from rec([0],0)
    counts=dict(graphs=0,partitions=0,integer_means=0,equality_partitions=0,
                nontrivial_equality_partitions=0,positive_mass_checks=0,
                maximum_positive_mass=0,cycle_examples=[])
    examples=[]
    for graph in nx.graph_atlas_g()+[nx.cycle_graph(n) for n in (10,14)]:
        n=len(graph)
        if n<2:continue
        A=nx.to_numpy_array(graph,dtype=np.int64);P=A@A;k=int(A.sum(axis=1)[0])
        if np.max(P-np.diag(np.diag(P)))>1 or not np.all(A.sum(axis=1)==k):continue
        counts['graphs']+=1
        if n<=7: ps=partitions(n)
        else: ps=([int(i in S) for i in range(n)] for S in combinations(range(n),n//2))
        for labels in ps:
            m=max(labels)+1; counts['partitions']+=1
            X=(np.arange(m)[None,:]==np.array(labels)[:,None]).astype(np.int64)
            h=X.sum(axis=0)
            if np.any((k*h)%n):continue
            counts['integer_means']+=1
            q=k*h//n;Z=A@X-q[None,:];G=Z.T@Z
            mandatory=np.flatnonzero((q*h)%2);r=len(mandatory)
            E=int(np.trace(G));B=E-2*r
            assert B>=0 and B%2==0
            row_energy=(Z*Z).sum(axis=1)
            bad=sum(int(row_energy[np.array(labels)==i].sum()> (2 if i in mandatory else 0)) for i in range(m))
            assert 2*bad<=B
            Q=X.T@Z;assert np.array_equal(Q,Q.T)
            cell_energies=[int(row_energy[np.array(labels)==i].sum()) for i in range(m)]
            good=set(i for i in mandatory if cell_energies[i]==2);matched=set()
            for i in good:
                js=np.flatnonzero(Q[i]);assert len(js)==2 and i in js
                j=int(js[js!=i][0])
                if j in good:
                    assert Q[j,i]==Q[i,j] and Q[j,j]==Q[i,i]
                    matched.add(i)
            assert r-len(matched)<=2*B
            assert np.all(Z.sum(axis=1)==0) and np.all(Z.sum(axis=0)==0)
            M=int(np.maximum(np.triu(G,1),0).sum());assert 4*M<=B*(B+2)
            counts['positive_mass_checks']+=1;counts['maximum_positive_mass']=max(counts['maximum_positive_mass'],M)
            if B==0:
                counts['equality_partitions']+=1
                if r:
                    counts['nontrivial_equality_partitions']+=1
                    pi={};sign={}
                    for i in range(m):
                        rows=np.flatnonzero((np.array(labels)==i)&(row_energy>0))
                        if i not in mandatory:assert len(rows)==0;continue
                        assert len(rows)==1
                        z=Z[rows[0]];assert abs(z[i])==1 and row_energy[rows[0]]==2
                        j=int(np.flatnonzero(z==-z[i])[0]);assert j in mandatory and j!=i
                        pi[i]=j;sign[i]=int(z[i])
                    assert sorted(pi.values())==list(mandatory)
                    assert all(pi[j]==i and sign[i]==sign[j] for i,j in pi.items())
                    if not any(x['n']==n and x['k']==k for x in examples):examples.append(dict(n=n,k=k,labels=labels,G=G.tolist(),pi=pi))
    # Positive off-diagonal control: three Heawood components, three equal classes.
    A=nx.to_numpy_array(nx.disjoint_union_all([nx.heawood_graph() for _ in range(3)]),dtype=np.int64)
    labels=[2]*42
    for v in list(range(7))+list(range(14,21)):labels[v]=0
    for v in list(range(7,14))+list(range(21,28)):labels[v]=1
    X=(np.arange(3)[None,:]==np.array(labels)[:,None]).astype(np.int64)
    Z=A@X-1;G=Z.T@Z;B=int(np.trace(G));M=int(np.maximum(np.triu(G,1),0).sum())
    assert M>0 and 4*M<=B*(B+2)
    counts['positive_mass_example']=dict(N=42,degree=3,B=B,M=M,G=G.tolist())
    counts['cycle_examples']=examples
    return counts

def ceil_sqrt(n):
    x=isqrt(n); return x+(x*x<n)

def large_parameters(c):
    t=2*c+3; b=int(sp.nextprime(max(10000,(12*t)**4)))
    k=b-t; S=t*(1+ceil_sqrt(b+(b-1)*ceil_sqrt(b)))
    assert 10*(k-S-114)>=9*k and 20*k>=19*b
    assert k>=35 and b>28*(t+1) and k>=(c+1)**2
    N=b*k; assert (k+c+1)**2<=N<(k+c+3)**2
    return dict(c=c,b=b,k=k,N=N,S=S,lower=k-S-114)

if __name__=='__main__':
    assert __debug__
    x=sp.Symbol('x'); char=sp.Matrix(H.tolist()).charpoly(x).as_expr()
    assert sp.expand(char-x*(x-2)*(x*x-6*x+6)*(x*x-4*x+2))==0
    assert np.array_equal(H.sum(axis=1),np.zeros(6,dtype=np.int64))
    assert list(H[0,1:4])==[-1,-1,-1]
    assert np.array_equal(H[1:4,1:4],2*np.eye(3,dtype=np.int64))
    # Exhaustive exact integer small-minority arithmetic controls.
    minorities=0
    for k in (35,40,50,101,200):
        for p in range(3*k//5+1):
            for m in range(3*k//5-p+1):
                assert k*(p+m)-2*p*m-28*min(p,m)>=k*abs(p-m)
                minorities+=1
    print(json.dumps(dict(H=H.tolist(),characteristic_polynomial=str(char),pure_six=pure_certificate(True),pure_four=pure_certificate(4),pure_pair=pure_certificate(False),graphs=graph_controls(),partition_controls=partition_controls(),small_minority_checks=minorities,explicit_candidates=[candidate(b,3,first) for b in (127,131,137,139,149) for first in (4,6)],large_parameters=[large_parameters(c) for c in range(101)]),indent=2,sort_keys=True))
