#!/usr/bin/env python3
"""Exact small criticality and minimum-witness checks; not a Lean certificate."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse
import hashlib
import json
import platform
import time


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def graph(n, edges):
    adj = [0] * n
    for u, v in edges:
        assert u != v
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def edges(adj):
    return [(u, v) for u in range(len(adj)) for v in members(adj[u]) if u < v]


def toggle_edge(adj, u, v):
    out = adj.copy()
    out[u] ^= 1 << v
    out[v] ^= 1 << u
    return out


def c4free(adj):
    return all((adj[u] & adj[v]).bit_count() <= 1
               for u, v in combinations(range(len(adj)), 2))


def maximum_sets(adj, allowed=None):
    allowed = (1 << len(adj)) - 1 if allowed is None else allowed

    @lru_cache(None)
    def alpha(mask):
        if not mask:
            return 0
        bit = mask & -mask
        v = bit.bit_length() - 1
        rest = mask ^ bit
        return max(alpha(rest), 1 + alpha(rest & ~adj[v]))

    def collect(mask, chosen):
        if not mask:
            yield chosen
            return
        bit = mask & -mask
        v = bit.bit_length() - 1
        rest = mask ^ bit
        if alpha(rest) == alpha(mask):
            yield from collect(rest, chosen)
        if 1 + alpha(rest & ~adj[v]) == alpha(mask):
            yield from collect(rest & ~adj[v], chosen | bit)

    return alpha(allowed), list(collect(allowed, 0))


def neighbor_union(adj, mask):
    union = 0
    for v in members(mask):
        union |= adj[v]
    return union


def private_roots(adj, I):
    roots = 0
    for v in range(len(adj)):
        if not ((I >> v) & 1):
            support = adj[v] & I
            if support.bit_count() == 1:
                roots |= support
    return roots.bit_count()


def saturated(adj):
    assert c4free(adj)
    return all(not c4free(toggle_edge(adj, u, v))
               for u, v in combinations(range(len(adj)), 2)
               if not ((adj[u] >> v) & 1))


def audit(name, adj, check_witnesses=True):
    assert c4free(adj)
    n = len(adj)
    full = (1 << n) - 1
    a, maxima = maximum_sets(adj)
    critical = []
    witness_count = tight_checks = 0
    exchange_sizes = set()
    for u, v in edges(adj):
        deleted = toggle_edge(adj, u, v)
        ae, witnesses = maximum_sets(deleted)
        assert a <= ae <= a + 1
        if ae == a:
            continue
        critical.append((u, v))
        forbidden = adj[u] | adj[v] | (1 << u) | (1 << v)
        assert maximum_sets(adj, full & ~forbidden)[0] == a - 1
        assert all(((J >> u) & 1) and ((J >> v) & 1) for J in witnesses)
        if not check_witnesses:
            continue
        for I in maxima:
            if ((I >> u) & 1) == ((I >> v) & 1):
                continue
            old, new = (u, v) if (I >> u) & 1 else (v, u)
            overlap = max((I & J).bit_count() for J in witnesses)
            for J in witnesses:
                if (I & J).bit_count() != overlap:
                    continue
                A = I & ~J
                B = J & ~I & ~(1 << new)
                K = adj[new] & A
                assert A.bit_count() == B.bit_count()
                assert K == ((adj[new] & I) & ~(1 << old))
                assert all(not ((adj[b] & I) & ~A) for b in members(B))
                exchange_sizes.add(A.bit_count())
                X = A
                while X:
                    neighborhood = neighbor_union(adj, X) & B
                    assert neighborhood.bit_count() >= X.bit_count()
                    if neighborhood.bit_count() == X.bit_count():
                        assert X & K
                    tight_checks += 1
                    X = (X - 1) & A
                witness_count += 1
    return {
        "name": name, "vertices": n, "edges": len(edges(adj)), "alpha": a,
        "maximum_sets": len(maxima), "private_root_counts": sorted({private_roots(adj, I) for I in maxima}),
        "critical_edges": len(critical), "alpha_critical": len(critical) == len(edges(adj)),
        "c4_saturated": saturated(adj), "minimum_witnesses_checked": witness_count,
        "witness_subsets_checked": tight_checks, "neutral_exchange_sizes": sorted(exchange_sizes),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    start = time.monotonic()
    cases = []
    for n in range(5, 18, 2):
        adj = graph(n, [(v, (v + 1) % n) for v in range(n)])
        case = audit(f"C{n}", adj)
        assert case["alpha"] == n // 2 and case["alpha_critical"]
        assert case["private_root_counts"] == [2]
        if n >= 7:
            assert not case["c4_saturated"]
        cases.append(case)
    cycle7 = graph(7, [(v, (v + 1) % 7) for v in range(7)])
    chorded = audit("C7_plus_0_2", toggle_edge(cycle7, 0, 2))
    assert chorded["alpha"] == 3 and not chorded["alpha_critical"]
    cases.append(chorded)
    friendship = graph(7, [(0, 2*i+1) for i in range(3)]
                       + [(0, 2*i+2) for i in range(3)]
                       + [(2*i+1, 2*i+2) for i in range(3)])
    case = audit("friendship_three_triangles", friendship)
    assert case["alpha"] == 3 and case["c4_saturated"] and not case["alpha_critical"]
    cases.append(case)
    subdivided_edges = []
    for k, (u, v) in enumerate(combinations(range(4), 2)):
        x, y = 4 + 2*k, 5 + 2*k
        subdivided_edges += [(u, x), (x, y), (y, v)]
    case = audit("K4_each_edge_replaced_by_length_three_path", graph(16, subdivided_edges))
    assert case["alpha"] == 7 and case["alpha_critical"]
    cases.append(case)
    output = {
        "status": "passed", "scope": "exact finite examples, not a root proof or Lean receipt",
        "python_version": platform.python_version(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "elapsed_seconds": round(time.monotonic() - start, 3), "cases": cases,
        "minimum_witnesses_checked": sum(c["minimum_witnesses_checked"] for c in cases),
        "witness_subsets_checked": sum(c["witness_subsets_checked"] for c in cases),
    }
    Path(args.output).write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps({k: v for k, v in output.items() if k != "cases"}, indent=2))


if __name__ == "__main__":
    main()
