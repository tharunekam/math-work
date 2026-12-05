"""Exhaustive two-row controls at the diameter transition."""
from itertools import combinations, product


def assignment_set(sites, p, q):
    return {(r,s) for r,s in product(range(p),range(q))
            if all(x % p == r or x % q == s for x in sites)}


for p,q in ((2,3),(3,5),(5,7),(5,11),(7,11)):
    tested = 0
    for h in range(p+1):
        for k in range(h+2):
            for sites in combinations(range(h+1),k):
                actual = assignment_set(sites,p,q)
                assert any(assignment_set(t,p,q) == actual for t in combinations(sites,min(k,3)))
                tested += 1
    four = (0,1,p,p+1)
    assert not assignment_set(four,p,q)
    assert all(assignment_set(t,p,q) for t in combinations(four,3))
    print(f"p={p}, q={q}, all {tested} subsets across H=0..{p} verified; four indispensable at H={p+1}.")

for p,q in ((2,3),(2,5),(3,5),(3,7),(5,7),(5,11),(7,11)):
    diameter = q+1 if p == 2 else p+q
    seen = {}
    for h in range(3,diameter+1):
        for middle in combinations(range(1,h),2):
            sites = (0,*middle,h)
            edges = {(b % p,b % q) for b in sites}
            if len(edges) != 4:
                continue
            for side in (0,1):
                centers = {edge[side] for edge in edges}
                if len(centers) != 2:
                    continue
                m,n = centers
                neighbors = [{edge[1-side] for edge in edges if edge[side] == x} for x in (m,n)]
                if all(len(N)==2 for N in neighbors):
                    overlap = len(neighbors[0] & neighbors[1])
                    seen.setdefault(overlap,h)
    assert seen.get(2) == diameter
    assert seen.get(1) == q
    assert seen.get(0) == (p+1 if q>p+1 else None)
    print(f"p={p}, q={q}, first diameters by neighbor overlap 0/1/2: "
          f"{seen.get(0)}, {seen.get(1)}, {seen.get(2)}.")
