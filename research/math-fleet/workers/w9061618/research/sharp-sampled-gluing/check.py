"""Verify the 3/2 budget and explicit Sidon-block witnesses for asymptotic sharpness."""
from itertools import combinations
from math import comb
import json

def differences(points):
    edges = {}
    for a, b in combinations(sorted(points), 2):
        d = b-a
        assert d not in edges, (a,b,d)
        edges[d] = (a,b)
    return edges

def witness(m):
    lower = {1 << i for i in range(m)}
    forbidden = differences(lower)
    e = len(forbidden)
    target = m*m
    # Each old difference gets one disjoint pair. The other points are isolated.
    singletons = target-e-1
    width = 2*max(forbidden, default=1)+1
    upper = set()
    matching = set()
    groups = [*sorted(forbidden), *([0]*singletons)]
    for i, gap in enumerate(groups):
        anchor = width * (4**i)
        upper.add(anchor)
        if gap:
            upper.add(anchor+gap)
            matching.add((anchor,anchor+gap))
    shift = max(upper,default=0)+2*max(lower)+1
    moved = {q+shift for q in upper}
    if moved:
        assert 2*max(lower) < min(lower)+min(moved)
        assert max(lower)+max(moved) < 2*min(moved)
    seen = differences(upper)
    conflicts = {pair for d,pair in seen.items() if d in forbidden}
    assert conflicts == matching and len(conflicts) == e
    assert len({q for pair in conflicts for q in pair}) == 2*e
    maximum_survivors = len(upper)-e
    assert len(upper) == m*m+comb(m,2)-1 and maximum_survivors == target-1
    return [m,e,len(upper),maximum_survivors,len(seen)]

def main():
    tests = [0,0,0]
    for m in range(1,257):
        for s in range(1,m+1):
            for extra in (0,1,s,2*s):
                n = (3*m*s+1)//2+extra
                assert comb(m,2)*comb(2*s*s,2) <= s*s*comb(n,2)
                tests[0] += 1
                if 2*s <= m:
                    assert 2*s*s <= n
                    tests[1] += 1
                else:
                    assert n-comb(m,2) >= s*s
                    tests[2] += 1
    rows = [witness(m) for m in range(1,21)]
    print(json.dumps({"budget_tests":tests[0],"sample_fits":tests[1],"direct_deletion":tests[2],
        "matching_obstructions":rows,"checked_upper_pairs":sum(r[-1] for r in rows)}, separators=(",",":")))
if __name__ == "__main__":
    main()
