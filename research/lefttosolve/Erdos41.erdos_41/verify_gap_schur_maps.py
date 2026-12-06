from itertools import combinations, combinations_with_replacement
from math import comb

def b3(A):
    sums = [sum(t) for t in combinations_with_replacement(A,3)]
    return len(sums) == len(set(sums))

def differences(A):
    return sorted({b-a for a,b in combinations(A,2)})

def gap_maps(A,B):
    D = differences(A)
    target = set(differences(B))
    cuts = [[(u,d-u) for u in D if u<=d-u and d-u in D] for d in D]
    assignment = {}
    def count(i):
        if i==len(D):
            assert len(set(assignment.values()))==len(D)
            return 1
        forced = {assignment[u]+assignment[v] for u,v in cuts[i]}
        if len(forced)>1:
            return 0
        candidates = target if not forced else target & forced
        result=0
        for v in candidates:
            assignment[D[i]]=v
            result+=count(i+1)
        assignment.pop(D[i],None)
        return result
    return count(0)

rows=maps=non_b3=0
for B in [[0,1,4,13,40],[0,6,14,23,47]]:
    assert b3(B)
    for n in range(3,7):
        for tail in combinations(range(1,11),n-1):
            A=(0,)+tail
            value=gap_maps(A,B)
            exact=b3(A)
            expected=2*comb(len(B),n) if exact else 0
            assert value==expected,(A,B,value,expected)
            rows+=1
            maps+=value
            non_b3 += not exact
print(dict(tested_source_target_pairs=rows,homomorphisms=maps,non_B3_source_pairs=non_b3))
