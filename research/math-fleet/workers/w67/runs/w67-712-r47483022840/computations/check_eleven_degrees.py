"""Independently test each potential 103-edge extension by vertex degrees.

Usage: python3 check_eleven_degrees.py eleven_orbit_inventory.json
Vertices 0..9 form a registered 75-edge family; vertex 10 has degree 28.
Every vertex in a candidate has degree at least 28, because its deletion
has at most 75 edges. The sum of degrees is 309. Thus precisely one of the
old vertices has degree 29, and all remaining old vertices have degree 28.
"""
import itertools
import json
import sys
from collections import Counter


def check_mask(mask):
    n = 10
    triples = list(itertools.combinations(range(n), 3))
    old = {t for i, t in enumerate(triples) if (mask >> i) & 1}
    assert len(old) == 75
    assert all(any(t not in old for t in itertools.combinations(q, 3))
               for q in itertools.combinations(range(n), 4))
    degree = [sum(i in t for t in old) for i in range(n)]
    nodes = 0
    full_graphs = 0
    for special in range(n):
        # The new vertex is fixed. Its link is a simple graph on 0..9.
        remaining = [28 + (i == special) - d for i, d in enumerate(degree)]
        assert sum(remaining) == 56
        adjacency = [0] * n

        def graph_search(i):
            nonlocal nodes, full_graphs
            nodes += 1
            if i == n:
                full_graphs += 1
                return
            if any(not 0 <= d <= n - i - 1 for d in remaining[i:]):
                return
            choices = []
            for j in range(i + 1, n):
                if remaining[j] == 0:
                    continue
                # Earlier graph rows are fixed; the edge ij would complete
                # a forbidden triangle exactly when such an earlier x exists.
                common = adjacency[i] & adjacency[j]
                if any((common >> x) & 1 and (x, i, j) in old for x in range(i)):
                    continue
                choices.append(j)
            for neighbors in itertools.combinations(choices, remaining[i]):
                for j in neighbors:
                    remaining[j] -= 1
                    adjacency[j] |= 1 << i
                graph_search(i + 1)
                for j in neighbors:
                    adjacency[j] ^= 1 << i
                    remaining[j] += 1

        graph_search(0)
    return {"base": str(mask), "nodes": nodes, "legal_graphs": full_graphs}


def verify(data):
    stage = data["stages"][-1]
    masks = [int(s) for s in stage["sources"]]
    assert stage["order"] == 11 and stage["size"] == 103 and len(set(masks)) == len(masks) == 20
    results = [check_mask(mask) for mask in masks]
    assert all(row["legal_graphs"] == 0 for row in results)
    return {"method": "independent degree-constrained row generation", "cases": results,
            "logical_prerequisite": "ex(10,3,4) <= 75 and the enumerated twenty 75-edge classes",
            "total_nodes": sum(row["nodes"] for row in results),
            "total_extensions": sum(row["legal_graphs"] for row in results)}


if __name__ == "__main__":
    with open(sys.argv[1]) as file:
        print(json.dumps(verify(json.load(file)), separators=(",", ":")))
