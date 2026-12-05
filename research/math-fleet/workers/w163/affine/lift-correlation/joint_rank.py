"""Independent GF(2) audit of the joint binary-lift event theorem.
Standard library only. Not a proof of the asymptotic Ramsey endpoint.
"""
from itertools import combinations
from random import Random
from collections import defaultdict
import json

def tri(a,b,c,f):
    return 0 if len({a,b,c})<3 else f[tuple(sorted((a^b,a^c,b^c)))]

def compatible(A,f):
    return all(sum(tri(*t,f) for t in combinations(q,3))%2==0 for q in combinations(A,4))

def event(A,B,f,idx):
    def al(a,c):return tri(A[0],a,c,f)
    def be(b,d):return tri(B[0],b,d,f)
    reps={}
    for a in A:
        for b in B:reps.setdefault(a^b,(a,b))
    P={(a,b):al(a,reps[a^b][0])^be(b,reps[a^b][1]) for a in A for b in B}
    edges={}
    def add(a,b,c,d,prim):
        e=tuple(sorted((a^b,c^d))); v=P[a,b]^P[c,d]^prim
        assert e[0]!=e[1]
        if e in edges:assert edges[e]==v
        edges[e]=v
    for a,c in combinations(A,2):
        for b in B:add(a,b,c,b,al(a,c))
    for b,d in combinations(B,2):
        for a in A:add(a,b,a,d,be(b,d))
    return edges

def cycle_eq(edges,idx):
    adj=defaultdict(list)
    for (x,y),v in edges.items():adj[x].append((y,v));adj[y].append((x,v))
    paths={};eq=[]
    for x in adj:
        if x in paths:continue
        paths[x]=(0,0); todo=[x]
        while todo:
            z=todo.pop(); m,b=paths[z]
            for y,v in adj[z]:
                if y not in paths:
                    paths[y]=(m^(1<<idx[tuple(sorted((z,y)))]),b^v);todo.append(y)
    for e,v in edges.items():
        x,y=e;m,b=paths[x];n,c=paths[y];mask=m^n^(1<<idx[e]);rhs=b^c^v
        if mask:eq.append((mask,rhs))
        else:assert not rhs
    return eq

def rank(rows):
    basis={};bad=False
    for m,b in rows:
        while m:
            p=m.bit_length()-1
            if p not in basis:basis[p]=(m,b);break
            n,c=basis[p];m^=n;b^=c
        else:bad|=bool(b)
    return len(basis),bad

def overlap_rank(E,F):
    overlap=E.keys()&F.keys();adj=defaultdict(set)
    for x,y in overlap:adj[x].add(y);adj[y].add(x)
    rem=set(adj);c=0
    while rem:
        c+=1;todo=[rem.pop()]
        while todo:
            for y in adj[todo.pop()]&rem:rem.remove(y);todo.append(y)
    return len(overlap)-len(adj)+c

def explicit():
    ones={(1,2,3),(1,4,5),(2,5,7),(3,5,6)}
    f={tuple(sorted((a,b,a^b))):int(tuple(sorted((a,b,a^b))) in ones)
       for a,b in combinations(range(1,8),2)}
    idx={e:i for i,e in enumerate(combinations(range(8),2))}
    A,B,C,D=(2,3,5),(4,5,6),(0,3,7),(1,3,5)
    assert all(compatible(X,f) for X in (A,B,C,D))
    E,F=event(A,B,f,idx),event(C,D,f,idx)
    cycle=[(0,3),(3,4),(4,6),(0,6)]
    assert len(E)==len(F)==15
    assert len({a^b for a in A for b in B})==len({c^d for c in C for d in D})==7
    assert [E[e] for e in cycle]==[1,0,0,0]
    assert [F[e] for e in cycle]==[0,0,0,0]
    assert overlap_rank(E,F)==3
    assert rank(cycle_eq(E,idx))==(9,False)
    assert rank(cycle_eq(F,idx))==(9,False)
    assert rank(cycle_eq(E,idx)+cycle_eq(F,idx))==(15,True)
    return {"cycle":cycle,"ranks":[9,9,3],"joint_inconsistent":True}

def run():
    rng=Random(163); checked=negative=positive=independent=0
    for n in (8,16,32):
        idx={e:i for i,e in enumerate(combinations(range(n),2))}
        dirs=sorted({tuple(sorted((a,b,a^b))) for a,b in combinations(range(1,n),2)})
        for seed in range(5):
            f={d:rng.randrange(2) for d in dirs}
            parts=[tuple(sorted(rng.sample(range(n),rng.randint(1,min(6,n))))) for _ in range(1800)]
            # Sort for explicit deterministic ordering across implementations.
            parts=sorted(set(a for a in parts if compatible(a,f)))
            events=[]
            for _ in range(800):
                A,B=rng.choice(parts),rng.choice(parts);E=event(A,B,f,idx);eq=cycle_eq(E,idx);r,b=rank(eq)
                assert not b;assert r==len(E)-len({a^b for a in A for b in B})+1
                events.append((A,B,E,eq,r))
            for _ in range(5000):
                A,B,E,Q,r=rng.choice(events);C,D,F,S,s=rng.choice(events)
                t=overlap_rank(E,F);j,bad=rank(Q+S);assert j==r+s-t
                diff={e:E[e]^F[e] for e in E.keys()&F.keys()}
                assert bad==any(b for _,b in cycle_eq(diff,idx))
                checked+=1
                if bad:negative+=1
                elif t:positive+=1
                else:independent+=1
    return dict(checked=checked,negative=negative,positive=positive,independent=independent,explicit=explicit())

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
