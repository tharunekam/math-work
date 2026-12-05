#!/usr/bin/env python3
"""Produce and independently verify an integral terminal-forest certificate."""
from math import gcd
from functools import reduce
import json

def det(a):
    n=len(a)
    if n==0:
        return 1
    x=[r[:] for r in a]
    sign,old=1,1
    for i in range(n-1):
        r=next((r for r in range(i,n) if x[r][i]),None)
        if r is None:
            return 0
        if r!=i:
            x[r],x[i]=x[i],x[r]
            sign=-sign
        for r in range(i+1,n):
            for c in range(i+1,n):
                v=x[i][i]*x[r][c]-x[r][i]*x[i][c]
                assert v%old==0
                x[r][c]=v//old
        old=x[i][i]
    return sign*x[-1][-1]

def check(degrees):
    assert reduce(gcd,degrees)==1 and min(degrees)>=1
    t=len(degrees)
    # A cluster is a list of physical terminals and its actual joining edges.
    colors=[]
    pools=[]
    for i,k in enumerate(degrees):
        this=[]
        for _ in range(k):
            this.append(([len(colors)],[]))
            colors.append(i)
        pools.append(this)
    while len({len(pool) for pool in pools})>1:
        lo=min(range(t),key=lambda i:len(pools[i]))
        hi=max(range(t),key=lambda i:len(pools[i]))
        updates=[]
        for left,edges in pools[lo]:
            right,old=pools[hi].pop()
            edge=next((a,b) for a in left for b in right if colors[a]!=colors[b])
            updates.append((left+right,edges+old+[edge]))
        pools[lo]=updates
    assert all(len(pool)==1 for pool in pools)
    trees=[pool[0] for pool in pools]
    c=[[sum(colors[u]==i for u in verts) for i in range(t)] for verts,_ in trees]
    assert abs(det(c))==1 and [sum(row[i] for row in c) for i in range(t)]==list(degrees)
    # Get physical old ball columns B = C^{-1}(e_i-e_t); C has cluster rows.
    cofactor=lambda i,j: (-1)**(i+j)*det([[c[r][k] for k in range(t) if k!=j] for r in range(t) if r!=i])
    b=[[(cofactor(i,j)-cofactor(t-1,j))//det(c) for i in range(t-1)] for j in range(t)]
    assert all(sum(d*row[j] for d,row in zip(degrees,b))==0 for j in range(t-1))
    assert [abs(det(b[:i]+b[i+1:])) for i in range(t)]==list(degrees)
    # An integral basis change spoils the conveniently simple reduced C*B, while
    # preserving the geometric criterion and the individual old cofactor sizes.
    for i in range(t-2):
        for row in b:
            row[i]+=2*row[i+1]
    verts=[v for vl,_ in trees[:-1] for v in vl]
    edges=[edge for _,el in trees[:-1] for edge in el]
    physical=[[int(v==a)-int(v==u) for a,u in edges]+b[colors[v]][:] for v in verts]
    val=det(physical)
    assert abs(val)==1
    return dict(degrees=degrees,ball_row_types=b,terminal_counts=c,physical_order=len(verts),corridors=len(edges),determinant=val)

def main():
    vectors=[[6,10,15],[8,12,21],[6,10,14,21],[6,10,14,22,35],[9,15,21,25],[4,9,16,25,36]]
    print(json.dumps([check(v) for v in vectors],indent=2))

if __name__=='__main__':
    main()
