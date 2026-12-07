"""Count extensions whose new triple maximizes an intrinsic degree-based deletion score."""
import sys
from itertools import combinations
from pathlib import Path

p = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("data")
pairs = {t: i for i, t in enumerate(combinations(range(11),2))}
triangles = list(combinations(range(11),3))
masks = [sum(1 << pairs[q] for q in combinations(t,2)) for t in triangles]
total = 0
for d in range(18):
    blob = (p / f"layer-{d}.bin").read_bytes()
    admissible = admissible_old = 0
    for j in range(0,len(blob),18):
        ids = blob[j:j+d]
        used = sum(masks[t] for t in ids)
        degree = [0]*11
        for t in ids:
            for a in triangles[t]: degree[a] += 1
        weights = [4**a for a in degree]
        base = [sum(weights[a] for a in triangles[t]) for t in ids]
        current = max(base,default=0)
        intersect = [0]*11
        for t,score in zip(ids,base):
            for a in triangles[t]: intersect[a] = max(intersect[a],score+3*weights[a])
        for i,(a,b,c) in enumerate(triangles):
            if used & masks[i]: continue
            admissible_old += 1
            value = 4*(weights[a]+weights[b]+weights[c])
            if value >= max(current,intersect[a],intersect[b],intersect[c]):
                admissible += 1
    print(d, admissible, admissible_old, flush=True)
    total += admissible
print("eligible extensions",total,flush=True)
