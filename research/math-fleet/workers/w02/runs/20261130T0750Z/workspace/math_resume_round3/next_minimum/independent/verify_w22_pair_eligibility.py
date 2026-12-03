"""Enumerate chordless length-five cycle walks; search non-neighbor residuals independently."""
from pathlib import Path
from collections import Counter
import hashlib
import json

base = Path(__file__).resolve().parents[3]
source = base / "math_resume_erdos1013/remaining_core/next_step/witness_22.json"
raw = source.read_bytes()
sha = hashlib.sha256(raw).hexdigest()
assert sha == "2847e56986c36f86cd714001d418fd760db60e472c6e9f04b678bddee306d22b"
data = json.loads(raw)
graph = {v:set() for v in range(data["vertices"])}
for u,v in data["edges"]:
    assert u != v and v not in graph[u]
    graph[u].add(v)
    graph[v].add(u)


def cycles(allowed):
    """Canonical start and direction only. Chords checked independently at returned walks."""
    found = set()
    def visit(seq):
        start, current = seq[0], seq[-1]
        if len(seq)==5:
            if start not in graph[current] or seq[1]>seq[-1]:
                return
            nodes = set(seq)
            if all(len(graph[v]&nodes)==2 for v in nodes):
                found.add(tuple(seq))
            return
        for w in graph[current]&allowed:
            if w>start and w not in seq:
                visit(seq+[w])
    for start in sorted(allowed):
        visit([start])
    return found

all_vertices=set(graph)
originals = sorted(cycles(all_vertices))
anti = set()
residual_sizes = Counter()
for i, c in enumerate(originals):
    cset = set(c)
    closed = cset.union(*(graph[v] for v in c))
    residual = all_vertices-closed
    residual_sizes[len(residual)] += 1
    for d in cycles(residual):
        anti.add(tuple(sorted((c,d))))
disjoint = sum(set(c).isdisjoint(d) for i,c in enumerate(originals) for d in originals[i+1:])
direct = {(c,d) for i,c in enumerate(originals) for d in originals[i+1:] if set(c).isdisjoint(d) and
          not any(set(d) & graph[v] for v in c)}
assert direct == anti
print(json.dumps({"source_sha256":sha, "n":len(graph),"m":sum(map(len,graph.values()))//2,
    "induced_five_cycles":len(originals), "disjoint_unordered_pairs":disjoint,
    "anticomplete_unordered_pairs":len(anti),"closed_neighborhood_complement_order_histogram":residual_sizes,
    "cross_check":"Residual walk enumeration equals direct cross-edge test on every disjoint cycle pair.",
    "eligible_pairs":sorted(anti)},indent=2,sort_keys=True))
