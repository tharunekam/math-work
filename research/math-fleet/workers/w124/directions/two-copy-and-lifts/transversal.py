"""Anchor one transverse STS(13) in a C5-semicyclic direction-design lift.

Select a triple orbit on each of the two Paley quotient-block orbits.  This
makes the choice of equal labels cyclic, while the 78 individual nonzero
point labels receive no symmetry constraints.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json
from paley_lift import rows_reduced

N = 13
F = 5
Q = sorted({i * i % N for i in range(1,N)})
R = sorted(set(range(1,N)) - set(Q))
PAIRS = tuple(combinations(range(N),2))

def orbit(row):
    return [tuple(sorted((x+t)%N for x in row)) for t in range(N)]

def assignment(a,b):
    blocks = orbit(Q) + orbit(R)
    triples = orbit(a) + orbit(b)
    pcount = Counter(p for triple in triples for p in combinations(triple,2))
    if any(pcount[p] != 1 for p in PAIRS):
        return None
    return blocks, triples

def examine(blocks, triples):
    # Normalize each row independently so its distinguished triple has value 0.
    unknowns = [(r,x) for r,row in enumerate(blocks) for x in row if x not in triples[r]]
    assert len(unknowns)==78
    positions = {rx:k for k,rx in enumerate(unknowns)}
    occurrences = {p:[r for r,row in enumerate(blocks) if set(p)<=set(row)] for p in PAIRS}
    assert all(len(v)==5 for v in occurrences.values())
    def form(pair,r):
        v = [0] * 78
        for x,sign in zip(pair,[1,-1]):
            if (r,x) in positions:
                v[positions[r,x]] = sign
        return v
    differences = {p:[form(p,r) for r in rs] for p,rs in occurrences.items()}
    equations = [[sum(c)%F for c in zip(*v)] for v in differences.values()]
    echelon = rows_reduced(equations,78)
    free = [k for k in range(78) if k not in echelon]
    def projected(v):
        for k,row in echelon.items():
            if v[k]:
                a=v[k];v=[(c-a*d)%F for c,d in zip(v,row)]
        return tuple(v[k] for k in free)
    constraints=set()
    for p,forms in differences.items():
        for (i,u),(j,v) in combinations(enumerate(forms),2):
            w=projected([(a-b)%F for a,b in zip(u,v)])
            if not any(w):
                return dict(rank=len(echelon),status='infeasible_by_linear_identity',
                            pair=p,rows=[occurrences[p][i],occurrences[p][j]])
            lead=next(c for c in w if c)
            constraints.add(tuple(c*pow(lead,-1,F)%F for c in w))
    # If a second row originally contained both coordinates of a distinguished
    # triple, this row comparison already bans zero labels and equal nonzero
    # labels there. Explicit singleton checks make this implication redundant.
    for r,row in enumerate(blocks):
        others=[x for x in row if x not in triples[r]]
        for x,y in combinations([triples[r][0]]+others,2):
            w=projected(form((x,y),r))
            if not any(w):
                return dict(rank=len(echelon),status='infeasible_by_row_identity',row=r,pair=[x,y])
            lead=next(c for c in w if c)
            constraints.add(tuple(c*pow(lead,-1,F)%F for c in w))
    assert len(free)<=12, ('larger search required',len(free))
    checked=0
    for vec in product(range(F),repeat=len(free)):
        if not any(vec) or next(i for i in vec if i)!=1: continue
        checked+=1
        if not all(sum(a*b for a,b in zip(vec,w))%F for w in constraints):continue
        labels=[0]*78
        for k,z in zip(free,vec):labels[k]=z
        for i,row in echelon.items():labels[i]=-sum(row[k]*labels[k] for k in free)%F
        design=[sorted([65]+[5*x+j for j in range(5)]) for x in range(13)]
        for r, row in enumerate(blocks):
            for t in range(F):
                design.append(sorted(5*x+((labels[positions[r,x]] if (r,x) in positions else 0)+t)%F for x in row))
        assert Counter(p for row in design for p in combinations(row,2)) == Counter(combinations(range(66),2))
        assert all(len(set(row)&set(range(0,65,5))) in [0,1,3] for row in design)
        return dict(rank=len(echelon),status='verified_design',design=design)
    return dict(rank=len(echelon),status='infeasible_after_exhaustion',dimension=len(free),checked=checked)

if __name__=='__main__':
    total=0
    for a,b in product(combinations(Q,3),combinations(R,3)):
        match=assignment(a,b)
        if match is None:continue
        total+=1
        print(json.dumps(dict(triples=[a,b],**examine(*match))),flush=True)
    print(json.dumps(dict(total_anchored_assignments=total,ordered_starter_pairs_considered=400)))
