"""Exhaust the orbital pencil combinations using arbitrary-precision bit sets."""
import sys
from collections import Counter
from itertools import combinations

def solve(model, orbits):
    n = len(orbits)
    masks = [tuple(sum(1 << t for t in row) for row in orbit) for orbit in orbits]
    weights = [[0]*4 for _ in range(117)]
    loads = []
    for i, orbit in enumerate(orbits):
        d = Counter(t for row in orbit for t in row)
        loads.append(list(d.items()))
        for t, c in d.items():
            weights[t][c] |= 1 << i
    unique = {}
    for i, w in enumerate(weights):
        unique.setdefault(tuple(w), i)
    representatives = list(unique.values())
    demands = [3]*117
    compatible = [0]*n
    for i,j in combinations(range(n),2):
        if all((a&b).bit_count()<=1 for a in masks[i] for b in masks[j]):
            compatible[i] |= 1 << j
            compatible[j] |= 1 << i
    calls = solutions = 0
    def choose(live, selected):
        nonlocal calls, solutions
        calls += 1
        if len(selected)==13:
            assert all(x==0 for x in demands)
            solutions += 1
            return
        if live.bit_count()<13-len(selected):
            return
        best = None
        for t in representatives:
            if not demands[t]:
                continue
            supply = sum(c*(w&live).bit_count() for c,w in enumerate(weights[t]) if 0<c<=demands[t])
            margin = supply-demands[t]
            if margin<0:
                return
            if best is None or margin<best[0]:
                best = margin,t
        margin,t = best
        for c in reversed(range(1,demands[t]+1)):
            possible = live & weights[t][c]
            if possible:
                break
        bit = possible & -possible
        i = bit.bit_length()-1
        after = live & compatible[i]
        for t,w in loads[i]:
            demands[t] -= w
            assert demands[t]>=0
            for m in range(demands[t]+1,4):
                after &= ~weights[t][m]
        choose(after, selected+(i,))
        for t,w in loads[i]:
            demands[t] += w
        if margin:
            choose(live^bit, selected)
    choose((1<<n)-1,())
    print('result',model,n,calls,0,solutions,flush=True)

with open(sys.argv[1]) as stream:
    for header in stream:
        model,n = map(int, header.split())
        orbits = []
        for _ in range(n):
            r = list(map(int,next(stream).split()))
            assert len(r)==27
            orbits.append([r[:9],r[9:18],r[18:]])
        solve(model,orbits)
