#!/usr/bin/env python3
"""Finite coloring certificates exclude augmentations with <=5 seed deletions.

The verifier uses explicit covers of tiny clause-intersection graphs. It
never relies on a MILP status, a heuristic clique bound, or a timeout.
"""
from collections import Counter
from itertools import combinations
import hashlib
import json
from pathlib import Path
import platform

HERE = Path(__file__).parent
raw = (HERE / "reference-q8-682.json").read_bytes()
seed = {tuple(e) for e in json.loads(raw)["edges"]}
cube = [(x, x ^ (1 << d)) for x in range(256) for d in range(8) if not (x >> d) & 1]
missing = sorted(set(cube) - seed)
clauses = {e: [] for e in missing}
for a, b in combinations(range(8), 2):
    for x in range(256):
        if (x >> a) & 1 or (x >> b) & 1:
            continue
        vertices = [x, x ^ (1 << a), x ^ (1 << a) ^ (1 << b), x ^ (1 << b)]
        square = {tuple(sorted((vertices[t], vertices[(t + 1) % 4]))) for t in range(4)}
        absent = square - seed
        assert absent
        if len(absent) == 1:
            clauses[next(iter(absent))].append(square & seed)
for family in clauses.values():
    assert len(family) >= 3
    assert all(len(s) == 3 for s in family)
    assert all(not a & b for a, b in combinations(family, 2))


def cover_bound(left, right):
    """Return a checked lower bound for removals hitting both clause families.

    A vertex cover of the clause-intersection graph leaves pairwise
    disjoint old-edge sets outside the cover. Their number is therefore
    a valid lower bound. Matching is only a way to produce a small cover;
    the returned cover and disjointness are checked directly.
    """
    adj = [[j for j, b in enumerate(right) if a & b] for a in left]
    mate = {}

    def augment(i, seen):
        for j in adj[i]:
            if j in seen:
                continue
            seen.add(j)
            if j not in mate or augment(mate[j], seen):
                mate[j] = i
                return True
        return False

    for i in range(len(left)):
        augment(i, set())
    matched_left = {i: j for j, i in mate.items()}
    zl = set(range(len(left))) - set(matched_left)
    zr = set()
    stack = list(zl)
    while stack:
        i = stack.pop()
        for j in adj[i]:
            if matched_left.get(i) == j or j in zr:
                continue
            zr.add(j)
            if j in mate and mate[j] not in zl:
                zl.add(mate[j])
                stack.append(mate[j])
    cover_left = set(range(len(left))) - zl
    cover_right = zr
    assert all(i in cover_left or j in cover_right for i, row in enumerate(adj) for j in row)
    independent_clauses = [left[i] for i in range(len(left)) if i not in cover_left]
    independent_clauses += [right[j] for j in range(len(right)) if j not in cover_right]
    assert all(not a & b for a, b in combinations(independent_clauses, 2))
    return len(independent_clauses)


def color_greedily(adj):
    colors = {}
    while len(colors) < len(adj):
        v = max((v for v in range(len(adj)) if v not in colors),
                key=lambda v: (len({colors[w] for w in adj[v] if w in colors}), len(adj[v]), -v))
        used = {colors[w] for w in adj[v] if w in colors}
        c = 0
        while c in used:
            c += 1
        colors[v] = c
    return [colors[v] for v in range(len(adj))]


results = []
certificates = []
for radius in (4, 5):
    eligible = [e for e in missing if len(clauses[e]) <= radius]
    adjacency = [set() for _ in eligible]
    bounds = {}
    for i, j in combinations(range(len(eligible)), 2):
        lower = cover_bound(clauses[eligible[i]], clauses[eligible[j]])
        bounds[i, j] = lower
        if lower <= radius:
            adjacency[i].add(j)
            adjacency[j].add(i)
    colors = color_greedily(adjacency)
    assert max(colors) + 1 <= radius
    assert all(colors[i] != colors[j] for i, row in enumerate(adjacency) for j in row)
    # Direct certificate check: any two eligible new edges assigned one
    # color require more than radius removals, using disjoint old-edge sets.
    same_color_pairs = 0
    for i, j in combinations(range(len(eligible)), 2):
        if colors[i] == colors[j]:
            same_color_pairs += 1
            assert cover_bound(clauses[eligible[i]], clauses[eligible[j]]) > radius
    certificates.append({
        "maximum_seed_deletions": radius,
        "edge_and_color": [[list(e), colors[i]] for i, e in enumerate(eligible)]
    })
    results.append({
        "maximum_seed_deletions": radius,
        "eligible_absent_edges": len(eligible),
        "compatibility_graph_edges": sum(map(len, adjacency)) // 2,
        "colors": max(colors) + 1,
        "color_class_sizes": dict(sorted(Counter(colors).items())),
        "same_color_pair_certificates_checked": same_color_pairs,
        "conclusion": f"At most {radius} previously absent edges can be added with at most {radius} seed deletions. No 683-edge augmentation lies in this neighborhood."
    })
(HERE / "seed-pair-coloring-certificate.json").write_text(json.dumps({
    "seed_sha256": hashlib.sha256(raw).hexdigest(), "certificates": certificates
}, separators=(",", ":")) + "\n")
print(json.dumps({
    "command": "python w33-research/overlap/q8-683/verify_seed_pair_neighborhood.py",
    "python": platform.python_version(), "exit_status": 0,
    "seed_sha256": hashlib.sha256(raw).hexdigest(), "results": results,
    "combined_conclusion": "Together with the at-most-three-deletion checker, every 683-edge square-free graph must remove at least six edges of this exact seed and add at least seven: symmetric difference at least 13.",
    "scope": "Exhaustive finite neighborhood certificate only; no global upper bound or Lean theorem."
}, indent=2))
