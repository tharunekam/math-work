"""Discover linear sufficient witnesses from all induced bipartite supports.

This is numerical discovery only. Conditions: isolated mass >=1/5, support
mass >=1/2, and one bipartite color has mass >=1/5; or isolated mass >=11/50.
"""
from pathlib import Path
import itertools
import json
import numpy as np
from analyze import m

ROOT = Path(__file__).resolve().parent
patterns = []
for mask in range(1, 8192):
    isolated = sum(1 << i for i in range(13)
                   if mask >> i & 1 and not (m.NEIGHBOR_MASKS[i] & mask))
    if isolated == 0:
        continue
    unseen = mask ^ isolated
    components = []
    valid = True
    while unseen and valid:
        seed = (unseen & -unseen).bit_length() - 1
        colors = {seed: 0}; stack = [seed]
        while stack and valid:
            i = stack.pop()
            for j in range(13):
                if not (mask >> j & 1) or not m.adj(i, j):
                    continue
                if j in colors:
                    if colors[j] == colors[i]:
                        valid = False
                        break
                else:
                    colors[j] = 1 - colors[i]; stack.append(j)
        if valid:
            a = sum(1 << i for i,c in colors.items() if c == 0)
            b = sum(1 << i for i,c in colors.items() if c == 1)
            components.append((a,b)); unseen &= ~(a|b)
    if not valid:
        continue
    if not components:
        patterns.append((mask, isolated, 0, 0))
    else:
        for bits in itertools.product([0,1], repeat=max(0,len(components)-1)):
            orientation = (0,) + bits
            a = sum(c[k] for c,k in zip(components,orientation))
            b = sum(c[1-k] for c,k in zip(components,orientation))
            patterns.append((mask, isolated, a, b))

data = np.load(ROOT / "endpoint-discovery.npz")
w = data['weights']
mat = lambda k: np.array([m.mask_vector(p[k]) for p in patterns],dtype=float)
u = w @ mat(1).T; a = w @ mat(2).T; b = w @ mat(3).T
cover = ((u+a+b >= .5-1e-9) & ((u >= .22-1e-9) |
         ((u >= .2-1e-9) & (np.maximum(a,b) >= .2-1e-9))))
covered = np.any(cover,axis=1)
selected = []
remaining = covered.copy()
while remaining.any():
    counts = (cover & remaining[:,None]).sum(axis=0)
    j = int(np.argmax(counts)); selected.append(j)
    remaining &= ~cover[:,j]
out = {"scope":"Numerical discovery only; no exhaustive domain coverage proof.",
       "pattern_count":len(patterns),"sample_count":len(w),
       "covered_count":int(covered.sum()),"uncovered_count":int((~covered).sum()),
       "greedy_pattern_count":len(selected),
       "selected_patterns":[{"support":patterns[i][0],"isolated":patterns[i][1],
                              "A":patterns[i][2],"B":patterns[i][3]} for i in selected],
       "uncovered_samples":[{"index":int(i),"weights":w[i].tolist(),
                              "optimal_cost":float(data['costs'][i])}
                              for i in np.flatnonzero(~covered)[:30]]}
(ROOT/'bipartite-pattern-discovery.json').write_text(json.dumps(out,indent=2)+'\n')
np.savez_compressed(ROOT/'bipartite-pattern-discovery.npz',patterns=np.array(patterns),
                    covered=covered,selected=np.array(selected))
print(json.dumps({k:v for k,v in out.items() if k not in ['selected_patterns','uncovered_samples']}),flush=True)
print(json.dumps(out['uncovered_samples'][:3]),flush=True)
