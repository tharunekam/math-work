"""Replay the paired-anchor constructions for targets 64, 90, 110, and 126."""
from collections import defaultdict
from csv import DictReader
from itertools import combinations, product
from pathlib import Path

def triangle(n):
    return n * (n-1) // 2

def spectrum_for(capacities):
    values = set()
    for n, capacity in enumerate(capacities):
        values.update(triangle(n)-2*edges for edges in range(capacity+1))
    return values

def largest_on_nine(L, shifts):
    """Translate one nonempty row to zero, then select the highest-degree columns."""
    assert len(set(shifts)) == len(shifts) and all(0 <= j < L for j in shifts)
    high = 0
    for a in range(1, min(4, L)+1):
        for rest in combinations(range(1, L), a-1):
            counts = [0]*L
            for i in (0, *rest):
                for d in shifts:
                    counts[(i+d) % L] += 1
            high = max(high, sum(sorted(counts, reverse=True)[:9-a]))
    return high

unrestricted = spectrum_for([(n//2)**2//4 for n in range(36)])
gaps = set(range(466)) - unrestricted
assert sorted(gaps) == [2,5,7,9,12,14,16,18,23,25,27,29,31,38,40,42,44,46,57,59,61,63,65,80,82,84,86,107,109,111,138]
first = {(c, m) for m in (64, 110) for c in range(m+1, 141) if c-1 in gaps}
assert len(first) == 11 and 63 in gaps and 109 in gaps

small = [[],[0],[0,1],[0,1,2],[0,1,3],[0,1,4],[0,1,4],[0,1,2,4],[0,1,4,2],[0,1,3,7],[0,1,3,7],[0,2,5,9,10],[0,2,5,10,11],[0,1,4,10,12],[0,1,4,10,12],[0,1,4,10,12],[0,1,4,10,12],[0,1,5,6,9,16]]
B = [0, 1, 4, 10, 12, 17]
diff = [a-b for a in B for b in B if a != b]
assert len(set(diff)) == len(diff) == 30
for L in range(1, 35):
    assert largest_on_nine(L, small[L] if L < 18 else B) <= 13
# For L >= 35, distinct signed differences in [-17,17] stay distinct modulo L.
# Hence any two left vertices share at most one neighbor.
capacities = []
for n in range(83):
    L = n//4
    capacities.append(L*len(small[L] if L < 18 else B))
attained = spectrum_for(capacities)
miss = set(range(triangle(71)+1)) - attained
other = {(k+h, m) for m, h in ((90, 2), (126, 1)) for k in miss if k+h > m}
assert len(other) == 623
assert sum(m == 90 for _, m in other) == 318
required = defaultdict(set)
for c, m in first | other:
    required[c].add(m)

def graph_spectrum(a, b, d, encoded):
    modes = [(encoded // 3**i) % 3 for i in range(9)]
    groups = [0]*a + [1]*b + [2]*d
    n = len(groups)
    colors = {}
    def paint(channel, i, j):
        mode = modes[channel]
        if mode == 0:
            return 0
        key = (channel,) if mode == 1 else (channel, i, j)
        if key not in colors:
            colors[key] = len(colors) + 1
        return colors[key]
    spokes = [paint(2*g + 1, i, -1) for i, g in enumerate(groups)]
    edges = {}
    cross = {(0, 1): 6, (0, 2): 7, (1, 2): 8}
    for i, j in combinations(range(n), 2):
        g, h = groups[i], groups[j]
        channel = 2*g if g == h else cross[g, h]
        edges[i, j] = paint(channel, i, j)
    c = len(colors) + 1
    assert 0 < n <= 2*c
    spectrum = set()
    for x, y in product(range(a+1), range(b+1)):
        chosen = list(range(x)) + list(range(a, a+y))
        seen = {0, *(spokes[i] for i in chosen)}
        seen.update(edges[i, j] for i, j in combinations(chosen, 2))
        spectrum.add(len(seen))
        for z in range(d):
            j = a+b+z
            seen.add(spokes[j])
            seen.update(edges[i, j] for i in chosen)
            chosen.append(j)
            spectrum.add(len(seen))
    assert c in spectrum
    return c, spectrum

with (Path(__file__).parent/"bin_witnesses.csv").open() as f:
    rows = list(DictReader(f))
assert len(rows) == 633
seen = set()
for row in rows:
    args = tuple(int(row[k]) for k in ("a","b","d","modes_base3"))
    assert args not in seen
    seen.add(args)
    c, spectrum = graph_spectrum(*args)
    required[c].intersection_update(spectrum)
assert not any(required.values())
print("Verified all 634 finite exceptions for targets 64, 90, 110, 126.")
