"""Reconstruct both marked graphs, every tail, its native faces and its dual graph."""
from collections import defaultdict, deque
from fractions import Fraction
from itertools import chain
from math import gcd
import json
import sys


def run(n):
    identity=(1,0,0,1)
    def neg(x):
        return tuple(-v%n for v in x)
    def canon(x):
        return min(x,neg(x))
    def s(x):
        a,b,c,d=x
        return (b,-a%n,d,-c%n)
    def t(x):
        a,b,c,d=x
        return (a,(a+b)%n,c,(c+d)%n)
    def ti(x):
        a,b,c,d=x
        return (a,(b-a)%n,c,(d-c)%n)
    def bfs(start,adj):
        h={start:0}; q=deque([start])
        while q:
            x=q.popleft()
            for y in adj(x):
                if y not in h:
                    h[y]=h[x]+1; q.append(y)
        return h
    def signed(x):
        return (s(x),neg(s(x)),t(x),ti(x))
    def projective(x):
        return tuple(map(canon,(s(x),t(x),ti(x))))
    def components(vertices,adj):
        todo=set(vertices)
        while todo:
            v=todo.pop(); comp={v}; q=[v]
            while q:
                for z in adj(q.pop()):
                    if z in todo:
                        todo.remove(z);comp.add(z);q.append(z)
            yield comp
    G=bfs(identity,signed)
    Q=bfs(canon(identity),projective)
    assert len(G)==2*len(Q)
    budget=defaultdict(int)
    deficient=0
    for x,d in G.items():
        if d<3:
            continue
        inward=sum(w for y,w in zip(signed(x),(1,1,2,2)) if G[y]<d)
        budget[d]+=inward-2
        if inward<2:
            deficient+=1
            assert inward==1
            y=next(y for y in signed(x) if G[y]<d)
            assert y[0]==y[3]==1 and y[2]==0
            k=y[1]; sig=1 if k<=n//2 else -1
            sponsor=neg((1,(k-sig)%n,0,1))
            assert G[sponsor]==d
            assert sum(w for z,w in zip(signed(sponsor),(1,1,2,2)) if G[z]<d)>=4
    assert all(b>=0 for b in budget.values())
    faces=set();at=defaultdict(set)
    for x in Q:
        a=x;face=[]
        for _ in range(3):
            face.extend([a,canon(s(a))]);a=canon(t(s(a)))
        assert a==x and len(set(face))==6
        f=frozenset(face);faces.add(f)
        for y in f:
            at[y].add(f)
    assert all(len(q)==2 for q in at.values())
    def dual(H):
        return {frozenset(v) for x,v in at.items() if v<=H}
    global_dual=dual(faces); assert len(global_dual)*2==3*len(faces)
    all_dual={f:set() for f in faces}
    for uv in global_dual:
        a,b=uv;all_dual[a].add(b);all_dual[b].add(a)
    stats=dict(n=n,order=len(G),signed_diameter=max(G.values()),deficient=deficient,
               failed_mixed_continuations=0,components=0,positive_rank_components=0,largest_rank=0,nonnegative_cubic=True)
    D=max(Q.values())
    for d in range(1,D+1):
        U={x for x,height in Q.items() if height>=d}
        for C in components(U,projective):
            E=sum(y in C for x in C for y in projective(x))//2
            F=set(f for x in C for f in at[x] if f<=C)
            tau=E-len(C)+1-len(F)
            H=set(chain.from_iterable(at[x] for x in C))
            rankH=sum(len(all_dual[f]&H) for f in H)//2-len(H)+1
            delta=sum(Q[x]==d+1 for x in C)-sum(Q[x]==d for x in C)
            deep=sum(Q[x]>=d+3 for x in C)
            invalid=0
            for x in C:
                if Q[x]!=d+2:
                    continue
                y=canon(s(x))
                if Q[y]!=d+1 or all(Q[canon(z)]!=d+2 for z in (t(y),ti(y))):
                    invalid+=1
            assert 0<=tau<=rankH and 2*delta+deep<=6*max(0,tau-1)
            assert 8*delta+2*invalid+deep<=16*max(0,tau-1)
            stats['failed_mixed_continuations']+=invalid
            stats['components']+=1;stats['positive_rank_components']+=tau>0
            stats['largest_rank']=max(stats['largest_rank'],tau)
    return stats


if __name__ == '__main__':
    for n in range(4,int(sys.argv[1])+1,2):
        print(json.dumps(run(n),separators=(',',':')),flush=True)
