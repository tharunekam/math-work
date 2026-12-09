#!/usr/bin/env python3
"""Dimension six: exact quotient compatibility graphs for short-row rank 0/1.
Python 3 standard library only. Each coloring is an independently checkable certificate.
"""
from itertools import product, combinations_with_replacement
from math import gcd
from functools import reduce
import json, sys
D=6
THRESHOLD=27 # exclude 27 exterior points, proving at most 32 odd points
TERN=list(product((-1,0,1), repeat=D))
ODD=[v for v in TERN if sum(x!=0 for x in v)%2]

def dot(v,b): return sum(x*y for x,y in zip(v,b))
def basis(r):
    if not any(r): return tuple(23**i for i in range(D))
    e=r[-1]
    return tuple([e*23**i for i in range(D-1)]+[-sum(r[i]*23**i for i in range(D-1))])

def graph(r):
    b=basis(r)
    if any(dot(v,b)==0 for v in TERN if any(v)):return None
    V=sorted({abs(dot(v,b)) for v in ODD}-{abs(x) for x in b})
    assert 0 not in V
    spans=[{dot(v,b) for v in TERN if v[i]==0} for i in range(D)]
    adj=[0]*len(V)
    for i,x in enumerate(V):
        for j in range(i):
            y=V[j]
            if all(x in S or y in S or x+y in S or x-y in S for S in spans):
                adj[i]|=1<<j;adj[j]|=1<<i
    return b,V,adj

def dsatur(adj):
    n=len(adj);colors=[-1]*n; sat=[set() for _ in adj];remaining=set(range(n))
    while remaining:
        v=max(remaining,key=lambda v:(len(sat[v]),adj[v].bit_count(),-v));remaining.remove(v)
        c=0
        while c in sat[v]:c+=1
        colors[v]=c
        z=adj[v]
        while z:
            bit=z&-z;z^=bit;sat[bit.bit_length()-1].add(c)
    assert all(colors[i]!=colors[j] for i in range(n) for j in range(i) if adj[i]>>j&1)
    return colors

def clique_search(adj,target):
    """Exact decision with sequential independent-set coloring at every node."""
    nodes=0
    def color_sort(P):
        order=[];bounds=[];c=0
        while P:
            c+=1;Q=P
            while Q:
                bit=Q&-Q;v=bit.bit_length()-1;P^=bit;Q^=bit;Q&=~adj[v]
                order.append(v);bounds.append(c)
        return order,bounds
    def dfs(P,C):
        nonlocal nodes
        nodes+=1
        if len(C)>=target:return C
        order,bounds=color_sort(P)
        for v,ub in zip(reversed(order),reversed(bounds)):
            if len(C)+ub<target:return None
            hit=dfs(P&adj[v],C+[v])
            if hit is not None:return hit
            P&=~(1<<v)
        return None
    return dfs((1<<len(adj))-1,[]),nodes

def rows():
    yield (0,)*D
    for r in combinations_with_replacement(range(4),D):
        if max(r)>=2 and sum(r)%2==0 and reduce(gcd,r)==1:yield r

def main():
    result=[]
    for r in rows():
        g=graph(r)
        if g is None:
            result.append(dict(row=r,degenerate=True));continue
        b,V,adj=g; colors=dsatur(adj);k=max(colors)+1
        item=dict(row=r,basis=b,vertices=V,edges=sum(x.bit_count() for x in adj)//2,colors=colors,color_count=k)
        if k>=THRESHOLD:
            witness,nodes=clique_search(adj,THRESHOLD);item.update(clique=witness,nodes=nodes)
        result.append(item)
        print(r,len(V),item['edges'],k,item.get('nodes'),item.get('clique'),file=sys.stderr,flush=True)
    print(json.dumps(dict(dimension=D,target=THRESHOLD,cases=result),indent=2))
if __name__=='__main__':main()
