"""Replay graph-symmetry transfers of exact quadratic certificates between simplices."""
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path

from compact import verify

ROOT = Path(__file__).parent
packet = json.loads((ROOT / "symmetry-cover.json").read_bytes())

def read_bound(name, key):
    raw = (ROOT / name).read_bytes()
    if sha256(raw).hexdigest() != packet[key]:
        raise ValueError("incorrect input digest for " + name)
    return json.loads(raw)

poly = read_bound("polytope.json", "polytope_sha256")
cells = read_bound("triangulation.json", "triangulation_sha256")["simplices"]
original = read_bound("checkpoint-2.json", "original_checkpoint_sha256")
vertices = poly["vertices"]
edges = {tuple(sorted(e)) for graph in poly["graphs"] if graph["key"] == poly["target"] for e in graph["edges"]}
perms = packet["automorphisms"]
for perm in perms:
    assert sorted(perm) == list(range(10))
    assert {tuple(sorted((perm[i], perm[j]))) for i, j in edges} == edges

def complete(node):
    return bool(node and ("policies" in node or ("children" in node and all(map(complete, node["children"])))))

@lru_cache(None)
def original_bounds(cell):
    stats = verify(cell, original[str(cell)])
    assert stats[1] == 0
    return stats

@lru_cache(None)
def inverse_image(cell, action):
    original_bounds(cell)
    perm = perms[action]
    points = [[vertices[i][perm.index(j)] for j in range(10)] for i in cells[cell]]
    matrix = [[Fraction(p[j]) for p in points] + [Fraction(i == j) for i in range(10)] for j in range(10)]
    for k in range(10):
        pivot = next(i for i in range(k, 10) if matrix[i][k])
        matrix[k], matrix[pivot] = matrix[pivot], matrix[k]
        v = matrix[k][k]
        matrix[k] = [x / v for x in matrix[k]]
        for i in range(10):
            if i != k:
                v = matrix[i][k]
                matrix[i] = [a - v*b for a, b in zip(matrix[i], matrix[k])]
    return [r[10:] for r in matrix]

def check(points, node):
    if "children" in node:
        i, j = node["edge"]
        assert 0 <= i < j < 10 and len(node["children"]) == 2
        mid = [(x+y)/2 for x,y in zip(points[i], points[j])]
        left, right = points.copy(), points.copy()
        left[j], right[i] = mid, mid
        return check(left, node["children"][0]) + check(right, node["children"][1])
    inverse = inverse_image(node["source"], node["map"])
    for point in points:
        coefficients = [sum(a*b for a,b in zip(row, point)) for row in inverse]
        assert sum(coefficients) == 1 and min(coefficients) >= 0
    return 1

leaves = 0
for key, tree in packet["cells"].items():
    assert not complete(original.get(key))
    points = [list(map(Fraction, vertices[i])) for i in cells[int(key)]]
    leaves += check(points, tree)
past = sum(complete(node) for node in original.values())
print(json.dumps({"previous":past, "new":len(packet["cells"]), "total":past+len(packet["cells"]),
                  "containment_leaves":leaves, "source_cells_replayed":original_bounds.cache_info().currsize}))
