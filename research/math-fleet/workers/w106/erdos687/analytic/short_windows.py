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
