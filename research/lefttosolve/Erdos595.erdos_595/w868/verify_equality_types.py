"""Recover the ambient host from the cycle space and count the actual isomorphism orbits."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

from critical_shadow import graph6, triangles


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def matroid_connected(edges, deleted):
    """Generate the restricted cycle space using fundamental cycles of a forest."""
    remaining = [i for i in range(len(edges)) if not deleted & (1 << i)]
    forest = [[] for _ in range(11)]
    relation = [1 << i for i in range(len(edges))]
    for i in remaining:
        u, v = edges[i]
        stack, visited = [(u, 0)], {u}
        path = None
        while stack:
            node, labels = stack.pop()
            if node == v:
                path = labels
                break
            for neighbor, edge in forest[node]:
                if neighbor not in visited:
                    visited.add(neighbor)
                    stack.append((neighbor, labels | (1 << edge)))
        if path is None:
            forest[u].append((v, i))
            forest[v].append((u, i))
        else:
            cycle = path | (1 << i)
            together = 0
            for j in bits(cycle):
                together |= relation[j]
            for j in bits(together):
                relation[j] = together
    return bool(remaining) and relation[remaining[0]].bit_count() == len(remaining)


def recover_stars(edges):
    stars = [0] * 11
    for i, (v, w) in enumerate(edges):
        stars[v] |= 1 << i
        stars[w] |= 1 << i
    # The last star is the sum of the previous ten. The host is connected.
    cuts = [0]
    for s in stars[:-1]:
        cuts.extend([cut ^ s for cut in cuts])
    if len(set(cuts)) != 1024:
        raise ValueError("unexpected cut-space dimension")
    bonds = []
    for cut in sorted(cuts[1:], key=int.bit_count):
        if not any((smaller & cut) == smaller for smaller in bonds):
            bonds.append(cut)
    intrinsic = {b for b in bonds if matroid_connected(edges, b)}
    if intrinsic != set(stars):
        raise ValueError("intrinsic cuts do not give exactly the vertex stars")
    return len(bonds)


def automorphisms(graph):
    n = len(graph)
    signatures = [tuple(sorted(graph[w].bit_count() for w in bits(row))) for row in graph]
    choices = [tuple(w for w in range(n) if signatures[w] == signature) for signature in signatures]
    order = sorted(range(n), key=lambda v: len(choices[v]))
    image = [-1] * n

    def visit(depth, used):
        if depth == n:
            yield tuple(image)
            return
        v = order[depth]
        for w in choices[v]:
            if used & (1 << w):
                continue
            if any(((graph[v] >> u) ^ (graph[w] >> image[u])) & 1 for u in order[:depth]):
                continue
            image[v] = w
            yield from visit(depth + 1, used | (1 << w))
    return list(visit(0, 0))


def core_size(faces, family):
    remaining = {i for i in bits(family)}
    while remaining:
        degree = Counter(x for i in remaining for x in faces[i])
        removable = {i for i in remaining if any(degree[x] == 1 for x in faces[i])}
        if not removable:
            break
        remaining -= removable
    return len(remaining)


def classify(code, families):
    graph = graph6(code.encode())
    edges = [(u, v) for u, v in combinations(range(11), 2) if graph[u] & (1 << v)]
    bonds = recover_stars(edges)
    ts = triangles(graph)
    index = {t: i for i, t in enumerate(ts)}
    edge_index = {e: i for i, e in enumerate(edges)}
    faces = [tuple(edge_index[e] for e in combinations(t, 2)) for t in ts]
    actions = []
    for permutation in automorphisms(graph):
        actions.append([index[tuple(sorted(permutation[v] for v in t))] for t in ts])
    minimum = set(families)
    if len(minimum) != len(families):
        raise ValueError("duplicate input")
    representatives = set()
    for f in families:
        orbit = {sum(1 << action[i] for i in bits(f)) for action in actions}
        if not orbit <= minimum:
            raise ValueError("family list is not invariant under host automorphisms")
        representatives.add(min(orbit))
    cores = Counter(core_size(faces, f) for f in representatives)
    return len(actions), bonds, len(representatives), cores


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    args = parser.parse_args()
    runs = json.loads(args.receipt.read_text())["runs"]
    rows = next(r["stdout"] for r in runs if r["name"] == "face_deletions")
    total, core_counts = 0, Counter()
    for row in rows.splitlines():
        if row.startswith("hosts "):
            break
        code, _, _, count, *masks = row.split()
        if int(count) != len(masks):
            raise ValueError("malformed input")
        if not masks:
            continue
        aut, bonds, num, cores = classify(code, list(map(int, masks)))
        print(code, "automorphisms", aut, "minimal cuts", bonds, "abstract types", num)
        total += num
        core_counts.update(cores)
    print("abstract extremizers", total)
    for size, count in sorted(core_counts.items()):
        print("types with", size, "faces left after elementary collapses", count)


if __name__ == "__main__":
    main()
