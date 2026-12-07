"""Replay reconstruction across each 27-point maximal arc of the three Zagreb designs."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json

def subsets(mask):
    while mask:
        item = mask & -mask
        yield item.bit_length() - 1
        mask ^= item

def covers(rows, n):
    through = [[i for i,m in enumerate(rows) if (m>>j)&1] for j in range(n)]
    nodes = 0
    answers = []
    def search(rem, picked):
        nonlocal nodes
        nodes += 1
        if not rem:
            answers.append(tuple(picked))
            return
        best = None
        for j in subsets(rem):
            available = [i for i in through[j] if rows[i] & rem == rows[i]]
            if not available:
                return
            if best is None or len(available) < len(best):
                best = available
        for i in best:
            search(rem ^ rows[i], picked+[i])
    search((1<<n)-1,[])
    return answers,nodes

def ternary_arcs(blocks):
    r = [[int(x in row) for x in range(66)] for row in blocks]
    pivot = []
    for c in range(66):
        i = len(pivot)
        j = next((j for j in range(i,143) if r[j][c]), None)
        if j is None:
            continue
        r[i],r[j] = r[j],r[i]
        if r[i][c] == 2:
            r[i] = [(2*v)%3 for v in r[i]]
        for j in range(143):
            if j != i and r[j][c]:
                r[j] = [(u-r[j][c]*v)%3 for u,v in zip(r[j],r[i])]
        pivot.append(c)
    free = sorted(set(range(66))-set(pivot))
    arcs = []
    for v in product(range(2),repeat=len(free)):
        w = [0]*66
        for c,a in zip(free,v):
            w[c] = a
        for i,c in enumerate(pivot):
            w[c] = -sum(r[i][j]*w[j] for j in free)%3
        if max(w)==1 and sum(w)==27:
            A = frozenset(i for i in range(66) if w[i])
            assert all(len(A.intersection(b)) in (0,3) for b in blocks)
            arcs.append(A)
    return arcs

def external_blocks(outside, solid, zero):
    pencils = {x:set(i for i,b in enumerate(solid) if x in b) for x in outside}
    pairs = [p for p in combinations(outside,2) if pencils[p[0]].isdisjoint(pencils[p[1]])]
    index = {p:i for i,p in enumerate(pairs)}
    assert len(pairs)==390
    neighbors = {x:{y for y in outside if y!=x and pencils[x].isdisjoint(pencils[y])} for x in outside}
    assert all(len(N)==20 for N in neighbors.values())
    cliques = []
    def grow(C,R):
        if len(C)==6:
            cliques.append(tuple(C))
            return
        for i,x in enumerate(R):
            if len(C)+len(R)-i<6:break
            grow(C+[x],[y for y in R[i+1:] if y in neighbors[x]])
    grow([],outside)
    masks = [sum(1<<index[p] for p in combinations(c,2)) for c in cliques]
    decomps,nodes = covers(masks,390)
    assert len(decomps)==1 and {cliques[i] for i in decomps[0]}==set(zero)
    return dict(cliques=len(cliques),decompositions=len(decomps),cover_nodes=nodes)

def internal_points(A,outside,solid):
    extindex = {x:i for i,x in enumerate(outside)}
    fragments = [sum(1<<extindex[x] for x in r if x in extindex) for r in solid]
    classes, cover_nodes = covers(fragments,39)
    rows = [sum(1<<i for i in c) for c in classes]
    assert len(set(rows))==len(rows) and all(len(c)==13 for c in classes)
    compat = []
    for i,m in enumerate(rows):
        compat.append(sum(1<<j for j,t in enumerate(rows) if i!=j and (m&t).bit_count()==1))
    through = [sum(1<<i for i,m in enumerate(rows) if m&(1<<j)) for j in range(117)]
    answers = []; nodes = 0
    def search(rem, demand, chosen):
        nonlocal nodes
        nodes += 1
        if len(chosen)==27:
            if max(demand)==0:answers.append(tuple(chosen))
            return
        if rem.bit_count()<27-len(chosen):return
        margin = None;options = 0
        for need,L in zip(demand,through):
            if not need:continue
            a = rem & L
            slack = a.bit_count()-need
            if slack<0:return
            if margin is None or slack<margin:margin,options=slack,a
        if not options:return
        cand = (options & -options).bit_length()-1
        d = demand[:]; lower = rem & compat[cand]
        for j in classes[cand]:
            assert d[j]>0
            d[j]-=1
            if not d[j]:lower &= ~through[j]
        search(lower,d,chosen+[cand])
        if margin:search(rem^(1<<cand),demand,chosen)
    search((1<<len(classes))-1,[3]*117,[])
    known = {sum(1<<i for i,b in enumerate(solid) if x in b) for x in A}
    assert len(answers)==1 and {rows[i] for i in answers[0]}==known
    return dict(pencils=len(classes),cover_nodes=cover_nodes,compatible_search_nodes=nodes,completions=len(answers))

def develop(x,g):
    return 1+13*((x-1)//13)+(x-1+g)%13 if x else 0

bases=json.loads((Path(__file__).resolve().parent/'../historical-bases.json').read_text())['zagreb']
for number,base in enumerate(bases,1):
    blocks=sorted({tuple(sorted(develop(x,g) for x in b)) for b in base for g in range(13)})
    assert len(blocks)==143 and len({p for b in blocks for p in combinations(b,2)})==2145
    arcs=ternary_arcs(blocks);A=arcs[0]
    assert len(arcs)==13 and {frozenset(develop(x,g) for x in A) for g in range(13)}==set(arcs)
    outside=sorted(set(range(66))-A);solid=[b for b in blocks if A.intersection(b)]
    zero=[b for b in blocks if not A.intersection(b)]
    assert len(solid)==117 and len(zero)==26
    print(json.dumps(dict(zagreb=number,orbit=13,arc=sorted(A),outside_completion=external_blocks(outside,solid,zero),
                          inside_completion=internal_points(A,outside,solid))),flush=True)
