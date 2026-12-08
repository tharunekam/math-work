"""Independently enumerate all Vega13 folds and check the exact rational obstructions.

Run with the directory containing the four pinned Vega16 inputs as the sole argument.
The witness file stores positive coordinates in increasing source-vertex order.
The denominator is their sum. Standard-library Python is sufficient.
"""
from collections import Counter
from functools import cache
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CROWN_POSITIVE = (0x300, 0x1800, 0x4200, 0x9000)
EXCLUDED = frozenset((
    21983, 22014, 54751, 54782, 65361, 65364, 65365, 65377,
    65393, 65418, 65441, 65442, 65443, 65450, 65505,
))


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def adjacency(n, edges):
    neighbors = [0] * n
    for a, b in edges:
        assert 0 <= a < b < n
        neighbors[a] |= 1 << b
        neighbors[b] |= 1 << a
    return neighbors


def chambers(mask, source, target):
    """Enumerate graph homomorphisms by exact forward checking."""
    vertices = tuple(bits(mask))
    order = sorted(vertices, key=lambda v: -(source[v] & mask).bit_count())
    neighbors = {v: tuple(bits(source[v] & mask)) for v in vertices}
    maximum = (1 << len(target)) - 1
    domains = [maximum if mask & (1 << v) else 0 for v in range(16)]
    colors = [-1] * 16
    signatures = set()
    total_count = 0

    def visit(remaining):
        nonlocal total_count
        if not remaining:
            total_count += 1
            if 4 in colors:
                fibers = [0] * len(target)
                for i in vertices:
                    fibers[colors[i]] |= 1 << i
                core = sum(fibers[:5])
                signatures.add((fibers[5], fibers[6], fibers[8], fibers[9], core))
            return
        v = min(remaining, key=lambda i: domains[i].bit_count())
        unseen = [i for i in remaining if i != v]
        for c in bits(domains[v]):
            colors[v] = c
            changed = []
            for k in neighbors[v]:
                if colors[k] >= 0:
                    continue
                old = domains[k]
                new = old & target[c]
                if new != old:
                    changed.append((k, old))
                    domains[k] = new
                if not new:
                    break
            else:
                visit(unseen)
            for k, old in changed:
                domains[k] = old
            colors[v] = -1

    visit(order)
    return total_count, signatures


def check_witness(mask, positive, signatures, independent, graph_edges):
    assert all(type(n) is int and n > 0 for n in positive)
    assert len(positive) == mask.bit_count()
    weight = [0] * 16
    for v, n in zip(bits(mask), positive, strict=True):
        weight[v] = n
    scale = sum(weight)

    @cache
    def mass(subset):
        return sum(weight[i] for i in bits(subset))

    assert 2 * mass(0xff) > scale
    assert mass(0x9500) <= mass(0x6a00)
    assert all(mass(s) > 0 for s in CROWN_POSITIVE)
    assert all(5 * mass(s) < 2 * scale for s in independent)
    for a, b, c, d, core in signatures:
        assert (2 * mass(core) <= scale or mass(b) > mass(a)
                or mass(c) > mass(a) or mass(d) > mass(c))
    ordered_energy = 2 * sum(weight[i] * weight[j] for i, j in graph_edges)
    return 25 * ordered_energy > 4 * scale * scale



def check_extreme_halves(mask, positive, edges):
    """Search exact half vertices, with both energies on denominator (2D)^2."""
    vertices = list(bits(mask))
    local = {v: i for i, v in enumerate(vertices)}
    size = 1 << len(vertices)
    full = size - 1
    nb = [0] * len(vertices)
    for a, b in edges:
        if a in local and b in local:
            i, j = local[a], local[b]
            nb[i] |= 1 << j
            nb[j] |= 1 << i
    doubled = [2*n for n in positive]
    D = sum(positive)
    mass = [0] * size
    ordered = [0] * size
    for m in range(1, size):
        bit = m & -m
        i = bit.bit_length() - 1
        prev = m ^ bit
        mass[m] = mass[prev] + doubled[i]
        ordered[m] = ordered[prev] + 2 * doubled[i] * mass[prev & nb[i]]
    all_pairs_expensive = True
    sparse_half = False
    for m, sm in enumerate(mass):
        residual = D - sm
        if residual < 0:
            continue
        for j in bits(full ^ m):
            if residual > doubled[j]:
                continue
            q = ordered[m] + 2 * residual * mass[m & nb[j]]
            complement = full ^ (m | (1 << j))
            qc = ordered[complement] + 2 * (doubled[j] - residual) * mass[complement & nb[j]]
            if 25 * min(q, qc) <= 4 * D * D:
                sparse_half = True
            if 25 * (q + qc) <= 8 * D * D:
                all_pairs_expensive = False
            if sparse_half and not all_pairs_expensive:
                return sparse_half, all_pairs_expensive
    return sparse_half, all_pairs_expensive


def main():
    root = Path(sys.argv[1])
    graph = json.loads((root / "graph-audit.json").read_text())
    ten = json.loads((root / "ten/registered-supports-920/all-induced-homomorphisms/certificate.json").read_text())
    circle = json.loads((root / "circular/support-extension.json").read_text())
    fold = json.loads((root / "thirteen/folds.json").read_text())
    masks = [r["mask"] for r in ten["positive"] + circle["maximalHomomorphisms"]]
    source = adjacency(16, graph["edges"])
    target = adjacency(13, fold["target_edges"])
    witnesses = dict(json.loads((HERE / "witnesses.json").read_text()))
    census = Counter()
    for m in range(65536):
        if not m & 255 or not all(m & q for q in CROWN_POSITIVE):
            continue
        if any(m & t == m for t in masks):
            continue
        census["residual_supports"] += 1
        count, signatures = chambers(m, source, target)
        if not count:
            assert m in fold["no_homomorphism"] and m not in witnesses
            census["no_graph_homomorphism"] += 1
            continue
        assert m not in fold["no_homomorphism"]
        census["reachable_supports"] += 1
        census["homomorphisms"] += count
        census["distinct_weighted_chambers"] += len(signatures)
        if m in EXCLUDED:
            assert m not in witnesses
            census["directly_excluded"] += 1
            continue
        positive = witnesses.pop(m)
        dense = check_witness(m, positive, signatures, graph["maximal_independent_masks"], graph["edges"])
        sparse, pair_obstruction = check_extreme_halves(m, positive, graph["edges"])
        census["witnesses_with_sparse_half"] += int(sparse)
        census["witnesses_satisfying_every_registered_hypothesis"] += int(dense and pair_obstruction)
        census["positive_rational_witnesses"] += 1
        census["witnesses_also_satisfying_density"] += int(dense)
    assert not witnesses
    assert [census[k] for k in ("residual_supports", "no_graph_homomorphism", "reachable_supports",
        "homomorphisms", "distinct_weighted_chambers", "directly_excluded", "positive_rational_witnesses"
    )] == [655, 116, 539, 20744, 15312, 15, 524]
    print(json.dumps(dict(census), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
