"""Finite exact sanity checks; not a proof or a Lean check."""
from itertools import combinations, product
from collections import defaultdict, Counter
from math import gcd
from random import Random


def line(a, b):
    assert a != b
    A, B = b[1]-a[1], a[0]-b[0]
    C = -A*a[0]-B*a[1]
    g = gcd(gcd(abs(A), abs(B)), abs(C))
    A, B, C = A//g, B//g, C//g
    return (A, B, C) if A > 0 or (A == 0 and B > 0) else (-A,-B,-C)


def audit(S):
    S = sorted(set(S)); n = len(S)
    lines = defaultdict(set)
    for a,b in combinations(S,2):
        lines[line(a,b)].update((a,b))
    if any(len(ps)>4 for ps in lines.values()): return None
    rich = {L for L,ps in lines.items() if len(ps)==4}
    P = {a: sum(a in lines[L] for L in rich) for a in S}
    # Store witnesses explicitly. Each Q neighbor is generated exactly once.
    Q = defaultdict(dict)
    for z in S:
        T = [(a,x,line(a,z)) for a in S if a!=z for x in lines[line(a,z)]-{a,z}]
        for (a,x,L),(b,y,K) in product(T, repeat=2):
            if L==K: continue
            assert (x,y) not in Q[a,b], (S,a,b,x,y,z)
            Q[a,b][x,y]=z
    rows=equal=different=0
    for a,b in product(S, repeat=2):
        E=D=0
        for c in S:
            if c==b: continue
            e=d=0
            for x,y in Q[a,b].keys() & Q[a,c].keys():
                z,w=Q[a,b][x,y],Q[a,c][x,y]
                if z==w:
                    assert {b,c,y,z}==lines[line(b,c)]
                    e+=1
                else:
                    assert {a,x,z,w}==lines[line(a,x)]
                    assert y not in lines[line(a,x)]
                    d+=1
            assert e<=4*int(line(b,c) in rich)
            assert d<=6*P[a]
            E+=e; D+=d
        assert E<=12*P[b] and D<=24*P[a], (S,a,b,E,D,P)
        equal+=E; different+=D; rows+=1
    assert equal<=48*n*len(rich)
    assert different<=96*n*len(rich)
    return rows,equal,different,len(rich)


if __name__=='__main__':
    rng=Random(105)
    G=list(product(range(4),repeat=2)); H=list(product(range(3),repeat=2))
    configs=[tuple(p for i,p in enumerate(H) if mask>>i&1) for mask in range(1<<len(H))]
    configs += [tuple(rng.sample(G,rng.randrange(17))) for _ in range(300)]
    configs += [tuple(G),tuple((x,x**4-10*x*x) for x in range(-5,6))]
    totals=Counter(); tested=0
    for S in configs:
        r=audit(S)
        if r is None: continue
        tested+=1
        totals.update(dict(zip(('ordered_rows','equal_witness_overlaps','different_witness_overlaps','four_rich_lines'),r)))
    print('configurations (including repeats):',tested)
    print(dict(totals))
