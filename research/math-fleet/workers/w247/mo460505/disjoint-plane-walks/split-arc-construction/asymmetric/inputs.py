"""Write all 53 models as solver input, with every pairwise compatible orbit."""
import argparse
import json
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("--max-multiplicity", type=int, default=9)
parser.add_argument("--all-orbits", action="store_true")
args = parser.parse_args()
records = json.loads((here.parent / "c13-starter-inventory.json").read_text())
S = list(map(tuple, records["S"]))

def point_shift(point):
    if point < 13:
        return (point + 1) % 13
    if point < 26:
        return 13 + (point - 12) % 13
    return 26

def build(starter):
    triples = S.copy()
    for color in range(13):
        triples.append((color, 13 + color, 26))
        for u,v in starter:
            triples.append(tuple(sorted((color, 13 + (color + u) % 13,
                                         13 + (color + v) % 13))))
    number = {triple: i for i,triple in enumerate(triples)}
    translate = [number[tuple(sorted(map(point_shift, t)))] for t in triples]
    edges = {(u,v): (c,i) for i,(c,u,v) in enumerate(triples) if i >= 26}
    perfect = defaultdict(list)
    def match(vertices, used, chosen):
        if not vertices:
            perfect[used].append(chosen)
            return
        x = vertices[0]
        for y in vertices[1:]:
            c, i = edges[x,y]
            if not used & (1 << c):
                match([v for v in vertices[1:] if v != y], used | (1 << c), chosen+[i])
    match(list(range(13,27)),0,[])
    classes = []
    for i, a in enumerate(S):
        for j, b in enumerate(S[:i]):
            if set(a).isdisjoint(b):
                colors = sum(1 << c for c in set(range(13))-set(a)-set(b))
                for matching in perfect[colors]:
                    classes.append(tuple(sorted([i,j]+matching)))
    index = {r:i for i,r in enumerate(classes)}
    assert len(index)==len(classes)
    orbits, seen = [], set()
    for row in classes:
        if row in seen:
            continue
        orbit = [row]
        for _ in range(12):
            orbit.append(tuple(sorted(translate[t] for t in orbit[-1])))
        assert len(set(orbit))==13 and all(r in index for r in orbit)
        seen.update(orbit)
        pairs = Counter(p for r in orbit for p in combinations(r,2))
        counts = Counter(t for r in orbit for t in r)
        if (args.all_orbits or max(pairs.values())==1) and max(counts.values())<=args.max_multiplicity:
            orbits.append([index[r] for r in orbit])
    return classes, orbits

for model, starter in enumerate(records["starters"]):
    rows, anchors = build(starter)
    print(model,len(rows),len(anchors))
    for row in rows:
        print(*row)
    for orbit in anchors:
        print(*orbit)
