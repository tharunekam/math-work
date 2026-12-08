"""Finite regression for generation 19 cell allocation; no analytic verification."""
from collections import defaultdict
from math import comb, isqrt
import random, json


def allocate(cells):
    # Each prime belongs to at most two cells; balance shared edges by an Euler tour.
    owners=defaultdict(list)
    for v, ps in enumerate(cells):
        for p in ps: owners[p].append(v)
    chosen=[set() for _ in cells]; edges=[]
    for p, vs in owners.items():
        assert 1 <= len(vs) <= 2
        if len(vs)==1: chosen[vs[0]].add(p)
        else: edges.append((*vs,p))
    dummy=len(cells); adj=[[] for _ in range(dummy+1)]
    def edge(a,b,p):
        i=len(edges); edges.append((a,b,p)); adj[a].append((i,b)); adj[b].append((i,a))
    for i,(a,b,p) in enumerate(edges): adj[a].append((i,b));adj[b].append((i,a))
    odd=[v for v in range(dummy) if len(adj[v])%2]
    for v in odd: edge(v,dummy,None)
    used=set()
    for start in range(dummy+1):
        stack=[start]
        while stack:
            v=stack[-1]
            while adj[v] and adj[v][-1][0] in used: adj[v].pop()
            if not adj[v]: stack.pop(); continue
            i,w=adj[v].pop();used.add(i);stack.append(w)
            a,b,p=edges[i]
            if p is not None: chosen[w].add(p)
    assert len(used)==len(edges)
    assert all(c<=p and len(c)>=len(p)//2 for c,p in zip(chosen,cells))
    assert len(set().union(*chosen))==sum(map(len,chosen))
    return sum(map(len,chosen)),len(edges)-len(odd)


def run():
    rng=random.Random(15440419); X=1000000
    sieve=bytearray(b'\x01')*(X+1);sieve[:2]=b'\x00\x00'
    for p in range(2,isqrt(X)+1):
        if sieve[p]:sieve[p*p::p]=b'\x00'*((X-p*p)//p+1)
    f=[1,2]
    while f[-2]+f[-1]<=X: f.append(f[-2]+f[-1])
    c=[]
    for t in range(1,100):
        a=comb(2*t,t)//(t+1)
        if a>X:break
        c.append((t,a))
    cells_tested=primes_allocated=shared=0
    for n in rng.sample(range(X//2,X+1),2048):
        cells=defaultdict(set)
        for s,a in enumerate(f,2):
            for t,b in c:
                p=n-a-b
                if p>=3 and p%2 and sieve[p]:
                    cells[s,(t+1).bit_count()-1].add(p)
        if cells:
            m,e=allocate(list(cells.values()));cells_tested+=len(cells);primes_allocated+=m;shared+=e
    synth_cells=synth_shared=0
    for _ in range(4096):
        k=rng.randrange(2,40);sets=[set() for _ in range(k)]
        for p in range(rng.randrange(1,150)):
            for v in rng.sample(range(k),rng.randrange(1,3)):sets[v].add(p)
        _,e=allocate(sets);synth_cells+=k;synth_shared+=e
    print(json.dumps(dict(seed=15440419,actual_targets=2048,actual_cells=cells_tested,actual_primes_allocated=primes_allocated,actual_shared_edges=shared,synthetic_cases=4096,synthetic_cells=synth_cells,synthetic_shared_edges=synth_shared,analytic_verified=False),sort_keys=True))
if __name__=='__main__':run()
