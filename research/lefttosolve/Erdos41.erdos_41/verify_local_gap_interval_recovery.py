from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb

sidon = exact = intervals = inner_tests = 0
for mask in range(1, 1 << 15):
    row = [i for i in range(15) if mask >> i & 1]
    gaps = {b-a: (a,b) for a,b in combinations(row, 2)}
    if len(gaps) != comb(len(row),2):
        continue
    sidon += 1
    counts = Counter(x+y for x in gaps for y in gaps if x+y in gaps)
    buckets = {}
    for a,b,c in combinations_with_replacement(row,3):
        buckets.setdefault(a+b+c,[]).append(1 if a==c else 3 if a==b or b==c else 6)
    excess = sum(x*y for ds in buckets.values() for x,y in combinations(ds,2))
    assert 3*(sum(counts.values())-2*comb(len(row),3)) == excess
    if excess:
        continue
    exact += 1
    for d,(a,b) in gaps.items():
        D = {k for k in gaps if k<=d}
        def end(u,h):
            return u==h or h-u in D
        def inside(u):
            return any(end(u,w) and end(w,d) for w in D)
        contained = {u for u in D if inside(u)}
        assert contained == {u for u,(c,e) in gaps.items() if a<=c<e<=b}
        inner_tests += len(D)
        sites = [i for i in row if a<=i<=b]
        assert counts[d] == 2*(len(sites)-2)
        atoms = {u for u in contained if not counts[u]}
        true_order = [y-x for x,y in zip(sites,sites[1:])]
        assert atoms == set(true_order)
        edges = {frozenset((u,v)) for u,v in combinations(atoms,2) if u+v in contained}
        assert edges == {frozenset(uv) for uv in zip(true_order,true_order[1:])}
        intervals += 1
print(dict(sidon=sidon,ordinary_B3=exact,recovered_intervals=intervals,local_containment_tests=inner_tests))
