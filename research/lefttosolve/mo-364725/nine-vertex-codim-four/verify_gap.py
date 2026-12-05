"""Independently audit the link list and check the two nine-vertex completion gaps."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import comb, factorial
from pathlib import Path
import json
import sys

VERTICES = tuple(range(8))
EDGES = tuple(combinations(VERTICES, 2))
TRIANGLES = tuple(combinations(VERTICES, 3))
FOUR_SETS = tuple(combinations(range(9), 4))
EDGE_INDEX = {e: i for i, e in enumerate(EDGES)}
TRIANGLE_INDEX = {t: i for i, t in enumerate(TRIANGLES)}
VERTEX_MASKS = tuple(sum(1 << i for i, t in enumerate(TRIANGLES) if v in t)
                     for v in VERTICES)
UPPER_COLUMNS = {t: sum(1 << i for i, q in enumerate(FOUR_SETS) if set(t) <= set(q))
                 for t in combinations(range(9), 3)}


def decode_graph(mask):
    return [edge for i, edge in enumerate(EDGES) if mask >> i & 1]


def certify_graph_list(graphs):
    """Unique canonical graphs and total labeled orbit mass certify completeness."""
    canonical = set()
    labeled = 0
    for graph in graphs:
        edges = decode_graph(graph)
        assert len(edges) == 10
        classes = defaultdict(list)
        for v in VERTICES:
            classes[sum(v in e for e in edges)].append(v)
        classes = [classes[d] for d in sorted(classes)]
        least = None
        automorphisms = 0
        for blocks in product(*(permutations(c) for c in classes)):
            labels = {v: i for i, v in enumerate(v for block in blocks for v in block)}
            mask = sum(1 << EDGE_INDEX[tuple(sorted((labels[a], labels[b])))] for a, b in edges)
            if least is None or mask < least:
                least = mask
                automorphisms = 1
            elif mask == least:
                automorphisms += 1
        assert least not in canonical and factorial(8) % automorphisms == 0
        canonical.add(least)
        labeled += factorial(8) // automorphisms
    assert labeled == comb(28, 10)
    return labeled


def independent(triples):
    pivots = {}
    for t in triples:
        vector = UPPER_COLUMNS[t]
        while vector:
            row = vector.bit_length() - 1
            if row not in pivots:
                pivots[row] = vector
                break
            vector ^= pivots[row]
        if not vector:
            return False
    return True


def eligible_rooted_graph(graph, total, counts):
    edges = decode_graph(graph)
    forced = [t for t in TRIANGLES if sum(e in edges for e in combinations(t, 2)) == 1]
    if len(forced) > total - 10:
        return None
    counts["capacity"] += 1
    root_triples = [e + (8,) for e in edges]
    if not independent(root_triples + forced):
        return None
    counts["binary"] += 1
    present = root_triples + forced
    degree_lower = [sum(v in t for t in present) for v in VERTICES]
    if sum(max(0, d - 10) for d in degree_lower) > 3 * (total - 30):
        return None
    counts["degree_excess"] += 1
    return root_triples, forced, degree_lower


def degree_extensions(root_triples, forced, degree_lower, total):
    candidates = [i for i, t in enumerate(TRIANGLES) if t not in forced]
    needed = total - len(root_triples) - len(forced)
    for extra in combinations(candidates, needed):
        mask = sum(1 << i for i in extra)
        degree = [d + (mask & at).bit_count() for d, at in zip(degree_lower, VERTEX_MASKS)]
        if min(degree) < 10:
            continue
        yield root_triples + forced + [TRIANGLES[i] for i in extra], degree + [10]


def check(graphs, total):
    counts = Counter()
    survivors = []
    witnesses = []
    for graph in graphs:
        rooted = eligible_rooted_graph(graph, total, counts)
        if rooted is None:
            continue
        survivors.append(graph)
        for family, degree in degree_extensions(*rooted, total):
            counts["full_families"] += 1
            family = set(family)
            assert len(family) == total and sum(degree) == 3 * total
            for q in FOUR_SETS:
                old = [t for t in combinations(q, 3) if t in family]
                if len(old) != 1:
                    continue
                t, = old
                good = [a for a in t if degree[a] == 10]
                if good:
                    witnesses.append([graph, q, t, good[0]])
                    break
            else:
                raise AssertionError(("unresolved", graph, sorted(family), degree))
    return {"total": total, "counts": dict(counts), "surviving_links": survivors,
            "free_ridges": witnesses}


if __name__ == "__main__":
    graphs = [int(s) for s in Path(sys.argv[1]).read_text().splitlines()]
    print(json.dumps({"unlabeled_links": len(graphs), "labeled_links": certify_graph_list(graphs)}))
    for total in (30, 31):
        print(json.dumps(check(graphs, total)))
