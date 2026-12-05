"""Generate regular C4-free graphs at all q+2 orders from q^2 to q^2+q+1.

The generator uses an odd prime field. The mathematical proof works over all
finite fields of odd order. The verifier uses only an ordinary edge list.
"""

import argparse
import hashlib
import json
from itertools import combinations
from math import isqrt


def construct(q: int, r: int) -> list[tuple[int, int]]:
    if q < 3 or q % 2 == 0 or any(q % d == 0 for d in range(3, isqrt(q) + 1, 2)):
        raise ValueError("q must be an odd prime")
    if not 0 <= r <= q + 1:
        raise ValueError("r must lie between 0 and q+1")

    def point(x: int, y: int) -> int:
        return x * q + (y % q)

    def center(x: int) -> int:
        return q * q + x

    def edge(u: int, v: int) -> tuple[int, int]:
        return (min(u, v), max(u, v))

    edges = {
        edge(point(a, y), point(b, a * b - y))
        for a, b in combinations(range(q), 2)
        for y in range(q)
    }

    def switch(u: int, v: int) -> None:
        """Replace one cross edge by an edge to each endpoint's own center."""
        edges.remove(edge(u, v))
        edges.add(edge(u, center(u // q)))
        edges.add(edge(v, center(v // q)))

    has_pole = r == q + 1
    center_count = min(r, q)
    pair_count = (q - 3) // 2 if r >= q else r // 2
    for i in range(pair_count):
        a, b = 2 * i, 2 * i + 1
        for y in range(2 if has_pole else 1, q):
            switch(point(a, y), point(b, a * b - y))

    if r < q and r % 2:
        a, b = r - 1, r
        fixed = (b * b * pow(2, -1, q)) % q
        for z in range(q):
            if z == fixed:
                continue
            u, v = point(a, a * b - z), point(b, z)
            edges.remove(edge(u, v))
            edges.add(edge(u, center(a)))
            reflected = (b * b - z) % q
            if z < reflected:
                edges.add(edge(v, point(b, reflected)))

    if r >= q:
        a, b, c = q - 3, q - 2, q - 1
        reflection_sum = (a * b - b * c + c * a) % q
        spare_ab_edge = has_pole
        for y in range(q):
            reflected = (reflection_sum - y) % q
            if y >= reflected:
                continue
            # The six-cycle is traversed from its two a-column vertices.
            cycle = []
            for label in (y, reflected):
                z = (a * b - label) % q
                cycle.extend((point(a, label), point(b, z), point(c, b * c - z)))
            for i in (0, 2, 4):
                if i == 0 and spare_ab_edge:
                    spare_ab_edge = False
                    continue
                switch(cycle[i], cycle[(i + 1) % 6])
        if has_pole:
            pole = center(q)
            for x in range(center_count - 1):
                edges.add(edge(center(x), pole))

    return sorted(edges)


def verify(n: int, k: int, edges: list[tuple[int, int]]) -> dict:
    adjacency = [set() for _ in range(n)]
    for u, v in edges:
        if not (0 <= u < v < n) or v in adjacency[u]:
            raise ValueError(f"non-simple or out-of-range edge {(u, v)}")
        adjacency[u].add(v)
        adjacency[v].add(u)
    for v, neighbors in enumerate(adjacency):
        if len(neighbors) != k:
            raise ValueError(f"vertex {v} has degree {len(neighbors)}, expected {k}")
    # A repeated pair of endpoints has two distinct common neighbors and is a C4.
    two_step_endpoints = set()
    for neighbors in adjacency:
        for pair in combinations(sorted(neighbors), 2):
            if pair in two_step_endpoints:
                raise ValueError(f"two distinct common neighbors for {pair}")
            two_step_endpoints.add(pair)
    encoded = "".join(f"{u} {v}\n" for u, v in sorted(edges)).encode("ascii")
    return {
        "vertices": n,
        "degree": k,
        "edges": len(edges),
        "pairs_with_one_common_neighbor": len(two_step_endpoints),
        "edge_list_sha256": hashlib.sha256(encoded).hexdigest(),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int, nargs="+", help="odd primes")
    parser.add_argument("--r", type=int, help="one offset, default: every offset")
    args = parser.parse_args()
    rows = []
    for q in args.q:
        for r in (range(q + 2) if args.r is None else [args.r]):
            rows.append({"q": q, "r": r, **verify(q * q + r, q - 1, construct(q, r))})
    print(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main()
