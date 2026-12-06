#!/usr/bin/env python3
"""Finite regression checks of the elementary inputs; not a proof of the estimates."""
from collections import Counter, defaultdict
from math import comb
from itertools import combinations
import json

# Two independent Catalan constructions and the exact registered odd-row criterion.
T = 2048
cat = [1]
for t in range(T):
    num = cat[-1] * 2 * (2*t+1)
    q, rem = divmod(num, t+2)
    assert rem == 0
    cat.append(q)
for t in range(1, T+1):
    assert cat[t] == comb(2*t,t)//(t+1)
    assert (cat[t] % 2 == 1) == ((t+1)&t == 0)
    if t > 1:
        assert cat[t] >= 2*cat[t-1]
F = [0, 1]
for _ in range(1, 512):
    F.append(F[-1]+F[-2])
assert all(2*F[s+1] >= 3*F[s] for s in range(2,512))
# Independent direct difference inventory: D<F_s<=3D, at most three pairs per D.
diffs = defaultdict(list)
for s in range(3,513):
    for r in range(2,s):
        d = F[s]-F[r]
        assert d < F[s] <= 3*d
        diffs[d].append((r,s))
assert max(map(len,diffs.values())) <= 3
odd_rows = [t for t in range(1,T+1) if cat[t]&1]
regressions=[]
for K in [2,3,4,5,6,8,16,32,64,128,256,512]:
    row_limit = [t for t in odd_rows if cat[t] <= 2*F[K]]
    for e in [0,1]:
        # C odd and p odd, so F_s must have the target parity.
        idx = [s for s in range(2,K+1) if F[s]%2==e]
        a = Counter(F[s]+cat[t] for s in idx for t in odd_rows)
        observed = sum(v*(v-1)//2 for v in a.values())
        # An independent scan of Catalan differences against the Fibonacci inventory.
        expected = 0
        for i,j in combinations(odd_rows,2):
            for r,s in diffs.get(cat[j]-cat[i],[]):
                if s <= K and F[s]%2==e and F[r]%2==e:
                    assert j in row_limit and i in row_limit
                    expected += 1
        assert observed == expected
        assert observed <= 3*len(row_limit)*(len(row_limit)-1)//2
        regressions.append([K,e,len(idx),len(a),observed])
print(json.dumps({'status':'PASS','scope':'finite checks only; not Lean or analytic theorem verification','catalan_rows':T,'odd_rows':odd_rows,'max_fibonacci_difference_multiplicity':max(map(len,diffs.values())), 'difference_pairs':sum(map(len,diffs.values())), 'regressions':regressions},indent=2))
