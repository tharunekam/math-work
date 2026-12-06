from itertools import combinations
from collections import Counter

# Normalize the four selected ridges of F. At equality each chosen neighbor
# has two outside rows; each outside row is shared by two chosen neighbors.
# For any outside label, the graph on its missing-index neighbors is a
# simple 2-regular graph on at most four vertices, hence has size 3 or 4.
# Eight neighbors force two groups of four, each a 4-cycle.
F=frozenset(range(4))
E=list(combinations(range(4),2))
cycles=[es for es in combinations(E,4) if set(Counter(v for e in es for v in e).values())=={2} and len(set(v for e in es for v in e))==4]
assert len(cycles)==3
cases=0; tests=0; maximum=0
for a in cycles:
    for b in cycles:
        rows={F-{i} for i in F}
        cols={F}
        for x,cycle in [(4,a),(5,b)]:
            cols.update((F-{i})|{x} for i in F)
            rows.update((F-set(e))|{x} for e in cycle)
        assert len(rows)==12 and len(cols)==9
        # A third outside label represents any new label. A column containing
        # a selected ridge needs at most one label not already in the rows.
        for c in map(frozenset,combinations(range(7),4)):
            if c in cols: continue
            d=sum(r<=c for r in rows); tests+=1; maximum=max(maximum,d)
            assert d<=2
        cases+=1
profiles=[]
for n in range(1,13):
    for s in range(1,n+1):
        for a in range(n+1):
            c=n-a-s
            if min(a,c)<2*s: continue
            if 6*(a-s)<=a*(a-1) and 6*(c-s)<=c*(c-1):
                profiles.append((n,a,c,s)); assert s==2
print(f'tight local configurations={cases}; extra chamber tests={tests}; max degree={maximum}')
print(f'cubic arithmetic profiles={len(profiles)}; distinct s={sorted({p[-1] for p in profiles})}')
print('PASS (exact local/combinatorial check; not a Lean verifier)')
