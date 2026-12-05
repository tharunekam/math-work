"""Adversarial finite validation of the saturated Ramsey-scale reservoir construction."""
from fractions import Fraction
from functools import cache
from itertools import combinations
from random import Random
import json

from audit import adjacency, maximal, triangle_free
from condition_audit import indices


def saturate(graph, seed):
    pairs=list(combinations(range(len(graph)),2))
    Random(seed).shuffle(pairs)
    graph=list(graph)
    for a,b in pairs:
        if not (graph[a] >> b & 1 or graph[a]&graph[b]):
            graph[a] |= 1<<b
            graph[b] |= 1<<a
    return tuple(graph)


def color(graph):
    result=[]
    for v,mask in enumerate(graph):
        used={result[w] for w in range(v) if mask >> w&1}
        result.append(next(c for c in range(len(graph)) if c not in used))
    return result


def assemble(base, reservoir, copies, t):
    n=len(base); m=len(reservoir)
    ordinary=n+m*copies
    edges=[(u,v) for u,v in combinations(range(n),2) if base[u]>>v&1]
    for i in range(copies):
        edges += [(n+m*i+u,n+m*i+v) for u,v in combinations(range(m),2) if reservoir[u]>>v&1]
    codes=color(base)
    hubs=[]
    for c in set(codes):
        for a in range(m):
            members=[z for z in range(n) if codes[z]==c]+[n+i*m+a for i in range(copies)]
            hubs.extend([members]*t)
    for bit in range((copies-1).bit_length()):
        for a in range(m):
            for b in range(m):
                if a!=b:
                    hubs.append([n+i*m+(a if i>>bit&1 else b) for i in range(copies)])
    for a,b in combinations(range(m),2):
        if not reservoir[a]>>b&1:
            hubs.append([n+i*m+x for i in range(copies) for x in (a,b)])
    for i,row in enumerate(hubs):
        edges.extend((ordinary+i,v) for v in row)
    return adjacency(ordinary+len(hubs),edges),ordinary


def connected(graph, remaining):
    reached=remaining & -remaining
    frontier=reached
    while frontier:
        adjacent=0
        for x in indices(frontier):
            adjacent |= graph[x]
        frontier=adjacent & remaining & ~reached
        reached |= frontier
    return reached==remaining


def independence(graph):
    @cache
    def solve(mask):
        if not mask:
            return (1,0,0)
        v=max(indices(mask),key=lambda u:(graph[u]&mask).bit_count())
        rest=mask^(1<<v)
        if not graph[v]&rest:
            n=mask.bit_count()
            return (1<<n,n*(1<<(n-1)),n)
        z0,w0,a0=solve(rest)
        z1,w1,a1=solve(rest&~graph[v])
        return z0+z1,w0+w1+z1,max(a0,1+a1)
    return solve


def run():
    k2=adjacency(2,[(0,1)])
    c5=adjacency(5,[(x,(x+1)%5) for x in range(5)])
    path=adjacency(3,[(0,1),(1,2)])
    empty=adjacency(2,[])
    instances=[('C5','K2',c5,k2,3,2),('K2','Path3',k2,path,3,2),
               ('C5','empty2',c5,empty,3,2),('K2','C5',k2,c5,2,2),
               ('C5','K2',c5,k2,15,2)]
    records=[]
    for j,(bn,fn,base,F,N,t) in enumerate(instances):
        base=saturate(base,0)
        initial,ordinary=assemble(base,F,N,t)
        b=len(base); m=len(F)
        h=len(initial)-ordinary
        full=(1<<len(initial))-1
        local=(1<<ordinary)-1
        assert triangle_free(initial)
        assert all(initial[u]>>v&1 or initial[u]&initial[v] for u,v in combinations(range(ordinary),2))
        Zb,Wb,ab=independence(base)((1<<b)-1)
        Fsolve=independence(F)
        Zf,Wf,af=Fsolve((1<<m)-1)
        q=max(Fraction(Fsolve(((1<<m)-1)^(1<<a))[0],Zf) for a in range(m))
        Z0=Zb*Zf**N
        mu0=Fraction(Wb,Zb)+N*Fraction(Wf,Zf)
        trials=[]
        for seed in [1,5,113]:
            graph=saturate(initial,seed)
            assert triangle_free(graph) and maximal(graph)
            assert all(graph[u]&local==initial[u]&local for u in range(ordinary))
            for d in range(t):
                for deleted in combinations(range(len(graph)),d):
                    assert connected(graph,full ^ sum(1<<v for v in deleted))
            solve=independence(graph)
            Z,W,alpha=solve(full)
            Zh,Wh,ah=solve(local)
            assert Zh==Z0 and Fraction(Wh,Zh)==mu0 and ah==ab+N*af
            odds=Fraction(Z-Z0,Z0)
            assert odds<=((1<<h)-1)*q**N
            assert alpha<=ab+N*af+h and Fraction(W,Z)>=(Z0*mu0/Z)
            trials.append({'seed':seed,'alpha':alpha,'Z':str(Z),'mean':str(Fraction(W,Z)),
                           'occupied_to_empty_odds':str(odds)})
        records.append({'B':bn,'F':fn,'N':N,'t':t,'h':h,'v':len(initial),'trials':trials})
    return records

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
