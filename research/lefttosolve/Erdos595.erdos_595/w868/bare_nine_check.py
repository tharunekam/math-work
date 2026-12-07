#!/usr/bin/env python3
"""Verify the six literal nine-vertex K4-free plays and each pointed link.
Usage: python3 bare_nine_check.py [bare-nine-plays.json]
"""
import itertools
import json
import sys
from pathlib import Path

data_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("bare-nine-plays.json")
data = json.loads(data_path.read_text(encoding="utf-8"))
roots = [0, 1, 3, 5, 8]
pools = [[], [], [2], [4], [6, 7]]
if data["backbone"] != roots or data["private_pools"] != pools:
    raise ValueError("incorrect named vertices or pools")
pairs = list(itertools.combinations(range(9), 2))
cases = list(itertools.combinations(range(1, 5), 2))
if [tuple(item["active_backbone"]) for item in data["plays"]] != cases:
    raise ValueError("incorrect face inventory")
for case, item in zip(cases, data["plays"]):
    mask = int(item["mask"])
    if mask < 0 or mask >= 1 << len(pairs):
        raise ValueError("mask out of range")
    edges = {p for bit, p in enumerate(pairs) if mask & (1 << bit)}
    def adj(x, y):
        return (min(x, y), max(x, y)) in edges
    if len(edges) != item["edge_count"]:
        raise ValueError(("edge count", case))
    if any(all(adj(x, y) for x, y in itertools.combinations(v, 2))
           for v in itertools.combinations(range(9), 4)):
        raise ValueError(("K4", case))
    if not all(adj(x, y) for x, y in itertools.combinations([0, roots[case[0]], roots[case[1]]], 2)):
        raise ValueError(("required face", case))
    if [a["backbone"] for a in item["spokes"]] != list(case):
        raise ValueError(("spoke inventory", case))
    for record in item["spokes"]:
        i = record["backbone"]
        root = roots[i]
        expected = set(roots[:i]) | set(pools[i])
        actual = {v for v in range(root) if adj(v, root)}
        if record["root"] != root or actual != expected or set(record["earlier_neighbour_labels"]) != expected:
            raise ValueError(("named earlier-neighbour set", case, i))
        pairs_map = record["pointed_iso_to_canonical_on_domain_order"]
        mapping = dict(pairs_map)
        if len(pairs_map) != len(expected) or set(mapping) != expected or mapping.get(0) != 0:
            raise ValueError(("domain or anchor",case,i))
        if set(mapping.values()) != set(range(len(expected))):
            raise ValueError(("canonical range",case,i))
        canonical_edges = {(0, 1)} | {(1, t) for t in range(2, i)} if i >= 2 else set()
        for x, y in itertools.combinations(expected, 2):
            if adj(x, y) != (tuple(sorted((mapping[x], mapping[y]))) in canonical_edges):
                raise ValueError(("pointed link not induced",case,i,x,y))
print("PASS: 6 plays, 756 four-subsets, 12 named and pointed spoke reports")
