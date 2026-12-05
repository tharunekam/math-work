"""Recompute certificates by bitset intersections, independently of verify()."""

import hashlib
import json
from itertools import combinations
from pathlib import Path

from square_band_graph import construct


def graph_statistics(n, edges):
    adjacency = [0] * n
    for u, v in edges:
        if not (0 <= u < v < n) or adjacency[u] & (1 << v):
            raise ValueError("invalid edge list")
        adjacency[u] |= 1 << v
        adjacency[v] |= 1 << u
    degrees = {bits.bit_count() for bits in adjacency}
    common_one = 0
    opposite_pairs = 0
    for a, b in combinations(adjacency, 2):
        shared = (a & b).bit_count()
        common_one += shared == 1
        opposite_pairs += shared * (shared - 1) // 2
    # Every cycle has two distinct pairs of opposite vertices.
    assert opposite_pairs % 2 == 0
    return degrees, common_one, opposite_pairs // 2


def main():
    rows = json.loads(Path(__file__).with_name("certificates.json").read_text())
    primes = (3, 5, 7, 11, 13, 17, 19, 23)
    assert [(row["q"], row["r"]) for row in rows] == [
        (q, r) for q in primes for r in range(q + 2)
    ]
    # Known four-cycle and known degree defect are positive sensitivity controls.
    assert graph_statistics(4, [(0, 1), (1, 2), (2, 3), (0, 3)]) == ({2}, 0, 1)
    assert graph_statistics(4, [(0, 1), (1, 2), (2, 3)]) == ({1, 2}, 2, 0)
    for row in rows:
        q, r = row["q"], row["r"]
        n, k = q * q + r, q - 1
        edges = construct(q, r)
        degrees, common_one, four_cycles = graph_statistics(n, edges)
        expected_pairs = n * k * (k - 1) // 2
        assert degrees == {k} and four_cycles == 0
        assert common_one == row["pairs_with_one_common_neighbor"] == expected_pairs
        assert row["vertices"] == n and row["degree"] == k
        assert len(edges) == row["edges"] == n * k // 2
        raw = "".join("%d %d\n" % e for e in sorted(edges)).encode("ascii")
        assert hashlib.sha256(raw).hexdigest() == row["edge_list_sha256"]
    print(f"PASS: {len(rows)} exact graph orders; 2 sensitivity controls; 0 four-cycles")


if __name__ == "__main__":
    main()
