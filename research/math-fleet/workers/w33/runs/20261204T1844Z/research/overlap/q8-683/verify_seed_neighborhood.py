#!/usr/bin/env python3
"""Exhaustively rule out all augmentations removing at most three seed edges.

This proves a stated finite neighborhood fact by complete enumeration, not
the global upper bound ex(Q8,C4)<=682 and not a Lean theorem.
"""
from collections import Counter
from itertools import combinations, product
import hashlib
import json
from pathlib import Path
import platform

HERE = Path(__file__).parent
raw = (HERE / "reference-q8-682.json").read_bytes()
source = json.loads(raw)
old = {tuple(e) for e in source["edges"]}
all_edges = {(x, x | (1 << i)) for x in range(256) for i in range(8) if not x & (1 << i)}
missing = sorted(all_edges - old)
critical = {e: [] for e in missing}
for i, j in combinations(range(8), 2):
    for x in range(256):
        if x & ((1 << i) | (1 << j)):
            continue
        y, z, w = x | (1 << i), x | (1 << j), x | (1 << i) | (1 << j)
        face = {(x, y), (x, z), (y, w), (z, w)}
        absent = face - old
        assert absent, "reference must be square-free"
        if len(absent) == 1:
            critical[next(iter(absent))].append(face & old)

# To add e, a final graph must remove an old edge from every critical face.
# Distinct faces through e share no edge other than e, so these three-edge
# sets are pairwise disjoint. Each retained seed edge can hit at most one.
for e, clauses in critical.items():
    assert len(clauses) >= 3
    assert all(len(c) == 3 for c in clauses)
    assert all(not a & b for a, b in combinations(clauses, 2))

# With exactly three removed seed edges, an enabled new edge must have
# exactly three critical faces, and the removals choose one edge in each.
removal_triples = {
    frozenset(removed)
    for e, clauses in critical.items() if len(clauses) == 3
    for removed in product(*clauses)
}
assert all(len(r) == 3 for r in removal_triples)
eligible_hist = Counter()
largest_cases = []
max_eligible = 0
for removed in removal_triples:
    eligible = [e for e in missing if all(c & removed for c in critical[e])]
    eligible_hist[len(eligible)] += 1
    if len(eligible) > max_eligible:
        max_eligible = len(eligible)
        largest_cases = []
    if len(eligible) == max_eligible:
        largest_cases.append({"removed": sorted(removed), "eligible_new_edges": eligible})
assert max_eligible <= 2
assert len(removal_triples) == 1133
assert eligible_hist == Counter({1: 1132, 2: 1})

receipt = {
    "command": "python w33-research/overlap/q8-683/verify_seed_neighborhood.py",
    "python": platform.python_version(), "exit_status": 0,
    "seed_sha256": hashlib.sha256(raw).hexdigest(),
    "seed_edges": len(old), "absent_edges": len(missing),
    "critical_face_count_histogram": dict(sorted(Counter(map(len, critical.values())).items())),
    "critical_face_old_edge_sets_pairwise_disjoint": True,
    "all_potentially_enabling_removal_triples": len(removal_triples),
    "eligible_new_edges_histogram": dict(sorted(eligible_hist.items())),
    "maximum_eligible_new_edges": max_eligible,
    "unique_maximum_case": largest_cases,
    "conclusion": "Every square-free graph obtained by removing at most3 edges from this exact682 seed and adding previously absent edges has at most682 edges. With3 removals at most2 new edges are even individually eligible. A683-edge graph must remove at least4 seed edges and has symmetric difference at least9.",
    "scope": "Exact exhaustive finite neighborhood computation with its elementary coverage proof; no global nonexistence or Lean claim."
}
print(json.dumps(receipt, indent=2))
