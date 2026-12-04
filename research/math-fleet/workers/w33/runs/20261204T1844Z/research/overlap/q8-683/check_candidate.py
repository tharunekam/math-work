#!/usr/bin/env python3
"""Independent exhaustive verification; rejects all square-containing candidates."""
import argparse
import collections
import hashlib
import itertools
import json
from pathlib import Path


def verify(path):
    raw = Path(path).read_bytes()
    data = json.loads(raw)
    n = data["n"]
    edges = [tuple(sorted(e)) for e in data["edges"]]
    assert len(edges) == len(set(edges)), "duplicate edges"
    assert all(0 <= a < b < 1 << n and (a ^ b).bit_count() == 1 for a, b in edges)
    eset = set(edges)
    degree = [0] * (1 << n)
    neighbors = [0] * (1 << n)
    for a, b in edges:
        degree[a] += 1
        degree[b] += 1
        neighbors[a] |= 1 << b
        neighbors[b] |= 1 << a
    hist = collections.Counter()
    bad = []
    for i, j in itertools.combinations(range(n), 2):
        for x in range(1 << n):
            if x & ((1 << i) | (1 << j)):
                continue
            y, z, w = x | (1 << i), x | (1 << j), x | (1 << i) | (1 << j)
            pattern = tuple(e in eset for e in [(x, y), (y, w), (z, w), (x, z)])
            k = sum(pattern)
            label = str(k) if k != 2 else ("2_opposite" if pattern[0] == pattern[2] else "2_adjacent")
            hist[label] += 1
            if k == 4:
                bad.append([x, i, j])
    # Check every vertex pair independently of coordinate-face enumeration.
    pair_cycle_count = sum(
        (neighbors[a] & neighbors[b]).bit_count() == 2
        for a in range(1 << n) for b in range(a + 1, 1 << n)
    )
    assert pair_cycle_count == 2 * len(bad)
    energy = sum(d * d for d in degree)
    deficit = hist["0"] - hist["2_opposite"]
    # For non-square-free candidates the defect identity has an extra +2*a4.
    assert energy == 2 * n * len(edges) - (1 << n) * n * (n - 1) // 4 + 2 * deficit + 2 * hist["4"]
    return {
        "path": str(path), "sha256": hashlib.sha256(raw).hexdigest(), "n": n,
        "vertices": 1 << n, "edges": len(edges), "c4_free": not bad,
        "square_cycles": len(bad), "face_histogram": dict(sorted(hist.items())),
        "degree_histogram": dict(sorted(collections.Counter(degree).items())),
        "degree_energy": energy, "empty_minus_opposite_faces": deficit,
        "bad_faces_base_direction_direction": bad,
        "all_vertex_pairs_checked": (1 << n) * ((1 << n) - 1) // 2,
        "scope": "Only c4_free=true constitutes a square-free graph witness. No search outcome proves a global upper bound."
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("path")
    parser.add_argument("--allow-infeasible", action="store_true")
    args = parser.parse_args()
    result = verify(args.path)
    print(json.dumps(result, indent=2))
    if not result["c4_free"] and not args.allow_infeasible:
        raise SystemExit(1)
