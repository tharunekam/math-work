"""Independent upper/lower checks for the twelve-length plane search.

This verifier builds a labelled graph and excludes a third vertex by the three
edge lengths (Heron's formula). It does not use graph colouring or the original
search or ring helpers. Input is the result JSONL, including each lower witness.
"""

import json
from itertools import combinations, product
from pathlib import Path


class Q3(tuple):
    def __new__(cls, a, b=0):
        return tuple.__new__(cls, (a, b))

    def __add__(self, other):
        return Q3(self[0]+other[0], self[1]+other[1])

    def __sub__(self, other):
        return Q3(self[0]-other[0], self[1]-other[1])

    def __mul__(self, other):
        return Q3(self[0]*other[0]+3*self[1]*other[1], self[0]*other[1]+self[1]*other[0])

    def positive(self):
        a,b=self
        if a>0 and b<0: return a*a>3*b*b
        if a<0 and b>0: return a*a<3*b*b
        return a>0 or b>0


def run(d, lengths, data):
    four=Q3(4)
    bad={(a,b,c) for a,b,c in product(range(12), repeat=3)
         if four*lengths[a]*lengths[b] == (lengths[a]+lengths[b]-lengths[c])*(lengths[a]+lengths[b]-lengths[c])}
    P=[]
    for a,b in product(range(12),repeat=2):
        x=d+lengths[a]-lengths[b]
        u=four*d*lengths[a]-x*x
        if u.positive():
            for side in (-1,1): P.append((x,u,side,a,b))
    assert len(P)==len(set((p[:3]) for p in P))==data['points']
    labels={}; graph=[0]*len(P)
    for i,j in combinations(range(len(P)),2):
        x,u,e,a,b=P[i]; z,v,f,h,k=P[j]
        # First test whether the two signed radicals can give the proposed length.
        t=(x-z)*(x-z)+u+v
        for color,L in enumerate(lengths):
            w=t-four*d*L
            if w.positive()!=(e==f) or w*w!=four*u*v: continue
            if (a,h,color) in bad or (b,k,color) in bad: break
            labels[i,j]=labels[j,i]=color
            graph[i]|=1<<j;graph[j]|=1<<i
            break
    assert len(labels)//2==data['edges']
    by_coords={p[:3]:i for i,p in enumerate(P)}
    witness=[by_coords[(Q3(*x),Q3(*u),e)] for x,u,e in data['witness_points']]
    assert len(witness)==len(set(witness))==10
    assert all((i,j) in labels for i,j in combinations(witness,2))
    assert all((labels[i,j],labels[i,k],labels[j,k]) not in bad for i,j,k in combinations(witness,3))
    # Forbidden triples calculated from pair lengths alone. Invalid pairs with
    # either anchor were already removed when assembling graph.
    triangle_masks={}
    for i,j in labels:
        if i>j: continue
        available=graph[i]&graph[j]; blocked=0
        while available:
            bit=available & -available; available-=bit; k=bit.bit_length()-1
            if (labels[i,j],labels[i,k],labels[j,k]) in bad: blocked|=bit
        triangle_masks[i,j]=triangle_masks[j,i]=blocked
    nodes=0
    def possible(chosen, candidates):
        nonlocal nodes
        nodes+=1
        if len(chosen)>=11: return True
        while candidates.bit_count()>=11-len(chosen):
            bit=candidates & -candidates; candidates-=bit; v=bit.bit_length()-1
            remainder=candidates&graph[v]
            for u in chosen: remainder &= ~triangle_masks[u,v]
            if possible(chosen+(v,),remainder): return True
        return False
    assert not possible((),(1<<len(P))-1)
    return nodes


if __name__=='__main__':
    folder=Path(__file__).resolve().parents[1]/'dihedral'
    records=[json.loads(s) for s in (folder/'palette12.jsonl').read_text().splitlines()]
    lengths=[Q3(*x) for x in records[0]['distance_palette']]
    assert len(set(lengths))==len(lengths)==12 and all(d.positive() for d in lengths)
    assert {Q3(*r['anchor']) for r in records[1:]}==set(lengths) and len(records)==13
    for r in records[1:]:
        print(r['anchor'],run(Q3(*r['anchor']),lengths,r),flush=True)
