#!/usr/bin/env python3
"""Bounded exact frozen-set investigation; does not settle the general question."""
from itertools import combinations
from pathlib import Path
import argparse
import hashlib
import json
import platform
import random
import time

import criticality_check as base


# Numeric graph data from Larson's own catalog, independently checked below.
CATALOG = r"""E~~w
F~[KG
FzEKW
Fn[kG
GbL|TS
G~?mvc
GbMmvG
Gb?kTG
GzD{Vg
Gb?kR_
GbqlZ_
GbilZ_
GbDKPG
HzCGKFo
H~|wKF{
Hj\x{F{
HnLk]My
HhcWKF_
HhKWKF_
HhCW[F_
HxCw}V`
HhcGKf_
HhKGKf_
Hh[gMEO
HhdGKE[
HhcWKE[
HhdGKFK
Hn[gGE@
Hn^zxU@
HlDKhEH
HhfJGE@
HnKmH]N
HnvzhEH
HhdJGM@
Hj~KHeF
HhdGHeB
HhXg[EO
HhGG]ES
H~Gg]f{
H~?g]vs
H~@w[Vs
Hn_k[^o""".splitlines()


def decode_graph6(s):
    n = ord(s[0]) - 63
    bits = [(ord(c) - 63) >> shift & 1 for c in s[1:] for shift in range(5, -1, -1)]
    result, k = [], 0
    for v in range(n):
        for u in range(v):
            if bits[k]:
                result.append((u, v))
            k += 1
    return base.graph(n, result)


def is_critical(adj, a):
    return all(base.maximum_sets(base.toggle_edge(adj, u, v))[0] == a + 1
               for u, v in base.edges(adj))


def single_swap_connected(adj, maxima):
    seen, queue = {maxima[0]}, [maxima[0]]
    for I in queue:
        for v in range(len(adj)):
            support = adj[v] & I
            if not ((I >> v) & 1) and support.bit_count() == 1:
                nxt = (I ^ support) | (1 << v)
                assert nxt in maxima
                if nxt not in seen:
                    seen.add(nxt)
                    queue.append(nxt)
    return len(seen) == len(maxima)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    start = time.monotonic()
    source_paths = [Path(__file__), Path(base.__file__)]
    hashes = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in source_paths}
    catalog = []
    for s in CATALOG:
        adj = decode_graph6(s)
        a, maxima = base.maximum_sets(adj)
        assert is_critical(adj, a)
        frozen = [list(base.members(I)) for I in maxima if base.private_roots(adj, I) == 0]
        assert not frozen
        catalog.append({"graph6": s, "alpha": a, "maximum_sets": len(maxima),
                        "c4free": base.c4free(adj), "frozen_maximum_sets": frozen})

    # Adjacency transcribed from the two diagrams in the original MO answer.
    mo_edge_lists = [
        [(1, 5), (5, 0), (0, 4), (4, 8), (8, 3), (3, 7), (7, 2),
         (2, 6), (6, 1), (9, 6), (9, 0), (9, 3)],
        [(1, 6), (6, 2), (2, 7), (7, 3), (3, 8), (8, 4), (4, 0),
         (0, 5), (5, 1), (9, 0), (9, 2), (9, 5)],
    ]
    mo_examples = []
    for k, edge_list in enumerate(mo_edge_lists, 1):
        mo_adj = base.graph(10, edge_list)
        aa, sets = base.maximum_sets(mo_adj)
        target = sum(1 << v for v in [1, 4, 7, 9])
        outside = ((1 << 10) - 1) ^ target
        private_counts = sorted({base.private_roots(mo_adj, I) for I in sets})
        connected = single_swap_connected(mo_adj, sets)
        assert base.c4free(mo_adj) and aa == 4 and is_critical(mo_adj, aa)
        assert len(sets) == (17 if k == 1 else 15)
        assert private_counts == [2, 3, 4] and connected
        assert target in sets and base.private_roots(mo_adj, target) == 3
        assert base.maximum_sets(mo_adj, outside)[0] == 3
        mo_examples.append({"diagram": k, "edges": base.edges(mo_adj), "alpha": aa,
                            "maximum_sets": len(sets), "private_root_counts": private_counts,
                            "single_swap_connected": connected,
                            "specified_set": list(base.members(target)),
                            "specified_set_private_roots": 3, "outside_alpha": 3})

    pairs = list(combinations(range(5), 2))
    lookup = {frozenset(pair): 5 + i for i, pair in enumerate(pairs)}
    sequence = []
    for i in range(5):
        sequence += [lookup[frozenset((2*i % 5, (2*i+1) % 5))],
                     lookup[frozenset((i, (i+2) % 5))]]
    cross = [(v, b) for pair, b in lookup.items() for v in pair]
    outer = [(sequence[i], sequence[(i+1) % 10]) for i in range(10)]
    adj = base.graph(15, cross + outer)
    a, maxima = base.maximum_sets(adj)
    assert base.c4free(adj) and a == 5 and len(maxima) == 6
    assert all(base.private_roots(adj, I) == 0 for I in maxima)
    assert all(base.maximum_sets(base.toggle_edge(adj, u, v))[0] == a
               for u, v in base.edges(adj))

    preserving = best_cross = 0
    for mask in range(1 << 10):
        candidate = base.graph(15, cross + [e for i, e in enumerate(outer) if (mask >> i) & 1])
        assert base.c4free(candidate)
        if base.maximum_sets(candidate)[0] != 5:
            continue
        preserving += 1
        count = sum(base.maximum_sets(base.toggle_edge(candidate, u, v))[0] > 5
                    for u, v in cross)
        best_cross = max(best_cross, count)
        assert count < 20
    assert preserving == 31 and best_cross == 15

    rng = random.Random(159)
    profiles = {}
    for _trial in range(300):
        candidate = adj.copy()
        order = base.edges(candidate)
        rng.shuffle(order)
        for u, v in order:
            deleted = base.toggle_edge(candidate, u, v)
            if base.maximum_sets(deleted)[0] == 5:
                candidate = deleted
        aa, sets = base.maximum_sets(candidate)
        assert aa == 5 and is_critical(candidate, aa)
        minimum_private = min(base.private_roots(candidate, I) for I in sets)
        assert minimum_private > 0
        key = f"edges={len(base.edges(candidate))}, min_private={minimum_private}"
        profiles[key] = profiles.get(key, 0) + 1

    assert hashes == {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in source_paths}
    output = {
        "status": "passed", "scope": "bounded examples; general frozen-critical question unresolved",
        "python_version": platform.python_version(), "source_sha256": hashes,
        "catalog_source": "https://independencenumber.wordpress.com/2014/09/21/alpha-critical-graphs/",
        "catalog_entries": len(catalog), "catalog_c4free": sum(c["c4free"] for c in catalog),
        "catalog": catalog,
        "mathoverflow_source": "https://mathoverflow.net/questions/121575/disjoint-maximum-independent-sets-in-alpha-critical-graphs/121673",
        "mathoverflow_examples": mo_examples,
        "fifteen_vertex_example": {"edges": base.edges(adj), "alpha": a,
                                   "maximum_sets": [list(base.members(I)) for I in maxima],
                                   "all_maximum_sets_frozen": True, "critical_edges": 0},
        "outside_edge_subsets": 1024, "subsets_preserving_alpha5": preserving,
        "best_critical_cross_edge_count": best_cross,
        "critical_trims": 300, "trim_seed": 159, "trim_profiles": profiles,
        "elapsed_seconds": round(time.monotonic() - start, 3),
        "lean_execution": False, "general_theorem_complete": False,
    }
    Path(args.output).write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps({key: output[key] for key in
                     ["status", "catalog_entries", "catalog_c4free", "outside_edge_subsets",
                      "subsets_preserving_alpha5", "best_critical_cross_edge_count",
                      "critical_trims", "elapsed_seconds", "source_sha256"]}, indent=2))


if __name__ == "__main__":
    main()
