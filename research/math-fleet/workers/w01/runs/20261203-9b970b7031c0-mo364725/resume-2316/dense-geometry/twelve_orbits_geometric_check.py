"""Independent actual-edge relation-span check for twelve explicit three-row supports allowing monochromes."""
from collections import Counter
from itertools import combinations, product
import json

from sympy import Matrix


EVENS = ((2,0,0), (0,2,0), (0,0,2))
G = ((0,1,-2), (0,1,2))
H = ((0,2,-1), (0,2,1))
RAIN = ((1,-1,-1), (1,-1,1), (1,1,-1), (1,1,1))
SUPPORTS = {
    111: EVENS + G + H + RAIN[:2],
    399: EVENS + G + H + ((1,0,-2), (1,0,2)),
    591: EVENS + G + H + RAIN[1:3],
    623: EVENS + G + H + RAIN[:3],
    1647: EVENS + G + H + RAIN,
    26643: EVENS + G + ((1,-2,0), (1,2,0), (2,0,-1), (2,0,1)),
}
BASE = SUPPORTS
SUPPORTS = {414: BASE[111], 1566: BASE[399], 2334: BASE[591], 2462: BASE[623],
            6558: BASE[1647], 106566: BASE[26643]}
for base in [2334,2462,6558]:
    SUPPORTS[base+1] = SUPPORTS[base] + ((0,0,3),)
    SUPPORTS[base+33] = SUPPORTS[base] + ((0,0,3), (0,3,0))
LOCKS = {m: {(2,3),(3,2)} for m in SUPPORTS}
LOCKS[106566] = {(2,3),(1,2),(3,1)}
for mask,types in SUPPORTS.items():
    for i in [2,3]:
        if any(t[i-1] == 3 for t in types):
            LOCKS[mask].add((i,i))
EDGES = tuple(combinations(range(4),2))
FACES = []
for vertex in range(4):
    a,b,c = (v for v in range(4) if v != vertex)
    FACES.append(tuple((EDGES.index(x),s) for x,s in
                       (((a,b),1),((a,c),-1),((b,c),1))))


def normalize(v):
    scale = next((1 if x>0 else -1 for x in v if x),1)
    return tuple(x*scale for x in v), scale


def face_data(edges, indices):
    surviving = [(k,edges[k]*s) for k,s in indices if edges[k]]
    v = [0,0,0]
    for k,x in surviving:
        v[abs(x)-1] += 1 if x>0 else -1
    labels = Counter(abs(x) for k,x in surviving)
    if len(surviving) == 1 or (len(surviving) == 2 and len(labels) == 2):
        return
    vector, orientation = normalize(v)
    arc, pair, ordinary = None,None,None
    if len(surviving) == 2:
        ordinary = (surviving[0][0],surviving[1][0],any(vector))
    if len(surviving) == 3 and len(labels) == 2:
        t,s = (x for x,n in labels.most_common())
        arc = (s,t)
        pair = tuple(k for k,x in surviving if abs(x)==t)
    if len(surviving)==3 and len(labels)==1:
        t = next(iter(labels))
        arc = (t,t)
        pair = tuple(k for k,x in surviving)
    return vector,orientation,arc,pair,ordinary


def run():
    relations = {m:set() for m in SUPPORTS}
    zero = (0,0,0)
    for edges in product(range(-3,4), repeat=6):
        faces = [face_data(edges, f) for f in FACES]
        if None in faces:
            continue
        types = {f[0] for f in faces} - {zero}
        for mask,support in SUPPORTS.items():
            if not types.issubset(support):
                continue
            rel = [0]*len(support)
            groups = [{k} for k in range(6)]
            ordinary = []
            for face,(v,sign,arc,pair,ordinary_edge) in enumerate(faces):
                if v != zero:
                    rel[support.index(v)] += (-1)**face*sign
                if ordinary_edge:
                    ordinary.append(ordinary_edge)
                if arc in LOCKS[mask]:
                    for b in pair[1:]:
                        left = next(g for g in groups if pair[0] in g)
                        right = next(g for g in groups if b in g)
                        if left != right:
                            groups.remove(right)
                            left.update(right)
            if not any(rel):
                continue
            component = {k:i for i,g in enumerate(groups) for k in g}
            pairs = [(sorted([component[a],component[b]]),bad) for a,b,bad in ordinary]
            if any(a==b and bad for (a,b),bad in pairs):
                continue
            if any(p==q and (bad or bad2) for (p,bad),(q,bad2) in combinations(pairs,2)):
                continue
            relations[mask].add(normalize(rel)[0])

    result = {}
    for m,supp in SUPPORTS.items():
        rank = Matrix(list(relations[m])).rank()
        required = len(supp)-3
        result[m] = dict(types=supp, locked_arcs=sorted(LOCKS[m]),
                         possible_nonzero_relations=sorted(relations[m]),
                         exact_rank=rank, required_rank=required)
    return result


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
