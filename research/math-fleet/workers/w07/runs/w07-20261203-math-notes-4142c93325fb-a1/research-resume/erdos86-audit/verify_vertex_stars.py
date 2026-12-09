"""Enumerate all single-star completions of the strict direction-pair Q7 optimum."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import runpy

q = runpy.run_path(str(Path(__file__).with_name('verify_q7.py')))
edges, n, h, degree = q['EDGES'], q['N'], q['retained'], q['degree']
summary = Counter()
for v in range(1 << n):
    conflicts = [(1 << i) | (1 << j) for i, j in combinations(range(n),2)
                 if h(i, v ^ (1 << j)) and h(j, v ^ (1 << i))]
    old = sum(1 << i for i in range(n) if h(i,v))
    best = None
    for choice in range(1 << n):
        if any((choice & pair) == pair for pair in conflicts):
            continue
        d = choice.bit_count()
        diff = (2*d-n)**2 - (2*degree(v)-n)**2
        for i in range(n):
            if (old ^ choice) & (1 << i):
                w = v ^ (1 << i)
                step = 1 if choice & (1 << i) else -1
                diff += (2*(degree(w)+step)-n)**2 - (2*degree(w)-n)**2
        assert diff % 8 == 0
        score = (d-old.bit_count(),-diff//8)
        if best is None or score > best:
            best = score
    summary[best] += 1
print('Best star changes (edge gain, defect decrease)', sorted(summary.items()))
assert summary == {(0,0):110, (0,1):10, (0,2):6, (0,3):2}

v = 4
assert {i for i in range(7) if h(i,v)} == {1,3,5}
new = edges ^ {(i, v & ~(1 << i)) for i in [0,1,3,4,5,6]}
faces = Counter()
for i, j in combinations(range(n), 2):
    for w in set(q['LAYERS'][i]) & set(q['LAYERS'][j]):
        a = int((i,w) in new) + int((i,w ^ (1 << j)) in new)
        b = int((j,w) in new) + int((j,w ^ (1 << i)) in new)
        faces[tuple(sorted([a,b]))] += 1
print('Exact E and face census after switching the choice at vertex 4',len(new),sorted(faces.items()))
assert len(new)==286 and faces[2,2]==0 and faces[0,0]-faces[0,2]==-1
