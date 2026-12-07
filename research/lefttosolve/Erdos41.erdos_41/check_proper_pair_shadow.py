"""Finite signed-palette, progression-hole and planted disjoint-rectangle checks."""
from itertools import combinations
from collections import Counter
import json
from check_sharp_noisy_defects import bose


def audit(row, F):
    incidences={}
    labels={a+b for a,b in combinations(row,2) if a not in F and b not in F}
    discarded=set()
    for p in labels:
        for z in row:
            d=p-z
            if d in F:
                assert incidences.setdefault(d,p)==p
                discarded.add(p)
    assert len(discarded)<=len(F)
    return len(discarded),len(labels)-len(discarded)


def main():
    results=Counter()
    for q in (17,23,43):
        row=bose(q)
        for H in (1,4,12,32,77,140):
            for s in (1,3,9,17):
                F=set(range(-H,H+1))|{s*k for k in range(-H,H+1)}
                lost,remain=audit(row,F)
                results.update(palettes=1,removedLabels=lost,remainingLabels=remain)
    # Isolate a nonvacuous planted pattern in an arbitrarily wide genuine (and stride) hole.
    L=8;M=16;base=M**(4*L+5)
    row=[];orig=[]
    for j in range(L):
        t=2*base+M**(4*j+4);orig.append(t)
        for k,gap in enumerate((0,3,12)):
            a=base+M**(4*j+k+1)
            row.extend((a,t+gap-a))
    from itertools import combinations_with_replacement
    tri=list(map(sum,combinations_with_replacement(row,3)))
    assert len(tri)==len(set(tri))
    pairs={a+b:(a,b) for a,b in combinations(row,2)}
    selected=[t+g for t in orig for g in (0,3,12)]
    assert len(set(i for p in selected for i in pairs[p]))==6*L
    K=base//20
    assert all(abs(p-a)>3*K for p in selected for a in row)
    print(json.dumps(dict(results)|dict(plantedMatching=L,simultaneouslyAvoidedStride=3,
                                        plantedPhysicalHoleRadius=str(3*K)),indent=2))


if __name__=='__main__':main()
