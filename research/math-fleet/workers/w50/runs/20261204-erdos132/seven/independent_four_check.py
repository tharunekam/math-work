from itertools import combinations
from collections import Counter

V = range(7)
E = list(combinations(V, 2))
masks = [sum(1 << E.index(e) for e in combinations(S, 2))
         for S in combinations(V, 4)]
counts = Counter()
for k in range(6):
    for C in combinations(range(21), k):
        m = sum(1 << e for e in C)
        if any(m & t == 0 for t in masks):
            counts[k, "independent"] += 1
            continue
        counts[k, "exception"] += 1
        d = Counter(v for e in C for v in E[e])
        T = tuple(v for v in V if d[v] == 2)
        assert k == 5 and len(T) == 3
        assert all(d[v] == 1 for v in V if v not in T)
        assert all(E.index(e) in C for e in combinations(T, 2))
assert counts == Counter({(0, "independent"): 1, (1, "independent"): 21,
    (2, "independent"): 210, (3, "independent"): 1330,
    (4, "independent"): 5985, (5, "independent"): 20244,
    (5, "exception"): 105})
print(sorted(counts.items()))
