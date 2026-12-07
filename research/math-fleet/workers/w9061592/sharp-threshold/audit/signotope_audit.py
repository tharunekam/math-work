"""Exhaust actual ordered triple orientations directly, without CNF or solver certificates."""
from collections import defaultdict
from itertools import combinations
import json


def check(n, exclude_caps=True, exclude_pentagons=True):
    # Triples are added in layers according to their greatest point.
    triples=sorted(combinations(range(n),3),key=lambda t:(t[2],t[0],t[1]))
    number={t:i for i,t in enumerate(triples)}
    quads=defaultdict(list)
    for a,b,c,d in combinations(range(n),4):
        ids=[number[t] for t in [(a,b,c),(a,b,d),(a,c,d),(b,c,d)]]
        quads[max(ids)].append(ids)
    fives=defaultdict(list)
    for points in combinations(range(n),5):
        by_middle=[[number[a,b,c] for a in points for c in points if a<b<c] for b in points[1:-1]]
        last=max(i for group in by_middle for i in group)
        fives[last].append(by_middle)
    layers={max(i for i,t in enumerate(triples) if t[2]==k-1):k for k in range(3,n+1)}
    survivors={str(k):0 for k in range(3,n+1)}
    rejected={"packet":0,"four_cap":0,"five_chord":0}
    nodes=0
    sign=[False]*len(triples)

    def extend(index):
        nonlocal nodes
        for bit in [False,True]:
            nodes+=1
            sign[index]=bit
            for q in quads[index]:
                v=[sign[i] for i in q]
                if sum(a!=b for a,b in zip(v,v[1:]))>1:
                    rejected["packet"]+=1
                    break
                if exclude_caps and not any(v):
                    rejected["four_cap"]+=1
                    break
            else:
                if exclude_pentagons and any(
                    all(all(sign[i]==sign[group[0]] for i in group) for group in groups)
                    for groups in fives[index]
                ):
                    rejected["five_chord"]+=1
                    continue
                if index in layers:survivors[str(layers[index])]+=1
                if index+1<len(sign):extend(index+1)

    extend(0)
    return {"n":n,"exclude_four_cap":exclude_caps,"exclude_chord_pentagon":exclude_pentagons,
            "tested_assignments_at_single_bit":nodes,"layer_survivors":survivors,"rejections":rejected}


def five_equivalence():
    points=range(5)
    triples=list(combinations(points,3))
    tested=0
    chord=0
    for mask in range(1<<len(triples)):
        o={t:bool(mask>>i&1) for i,t in enumerate(triples)}
        homogeneous=all(len({v for (a,b,c),v in o.items() if b==j})<=1 for j in points)
        quad_good=all(o[a,b,c]==o[a,b,d] and o[a,c,d]==o[b,c,d]
                      for a,b,c,d in combinations(points,4))
        assert homogeneous==quad_good
        tested+=1
        chord+=homogeneous
    return {"five_tables":tested,"quad_and_chord_good":chord}


if __name__=="__main__":
    certificate=check(8)
    unrestricted=check(6,False,False)
    assert certificate["layer_survivors"]["8"]==0
    assert unrestricted["layer_survivors"]=={"3":2,"4":8,"5":62,"6":908}
    print(json.dumps({"counterexample_search":certificate,"unrestricted_control":unrestricted,
                      "five_equivalence":five_equivalence()},indent=2))
