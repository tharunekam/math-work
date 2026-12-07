"""Check affine pentagon fixtures or the complete minimum-degree assembly.

Run without arguments for the original affine fixtures. Use --assembly to check
all eight trimmed graphs, including the backbone and its attachment edges.
Requires Python 3.10+ and the accompanying balanced_replay.py and sharpness.py.
"""

import argparse
from fractions import Fraction
from math import isqrt

from balanced_replay import add_edge, connected_after_deletion, graph_from_edges
from sharpness import independence_number, packing_number, short_cycles, vertices


def construct(q, h):
    lines = [(u, v) for u in range(q) for v in range(q)]
    core = [[5 * j + i for j in range(len(lines))] for i in range(5)]
    outer = [[5 * q**2 + i * h * q + j for j in range(h * q)] for i in range(5)]
    graph = [0] * (5 * q**2 + 5 * h * q)
    for i in range(5):
        for j, (u, v) in enumerate(lines):
            a = core[i][j]
            add_edge(graph, a, core[(i + 1) % 5][j])
            for x in range(h):
                add_edge(graph, a, outer[i][q * x + (u * x + v) % q])
    return graph, core, outer


def layer_weights(graph, core, outer):
    """For every choice of this layer's core vertices, optimize its outsiders."""
    mask = sum(1 << v for v in outer)
    blocked = [0] * (1 << len(core))
    weight = [len(outer)]
    for s in range(1, len(blocked)):
        b = s & -s
        blocked[s] = blocked[s ^ b] | (graph[core[b.bit_length() - 1]] & mask)
        weight.append(s.bit_count() + len(outer) - blocked[s].bit_count())
    return weight


def subset_maxima(values, counts, bits):
    """For each mask maximize over submasks and count the optimal choices."""
    best = values.copy()
    ways = counts.copy()
    for i in range(bits):
        b = 1 << i
        for start in range(b, len(best), 2 * b):
            for s in range(start, start + b):
                t = s ^ b
                if best[t] > best[s]:
                    best[s], ways[s] = best[t], ways[t]
                elif best[t] == best[s]:
                    ways[s] += ways[t]
    return best, ways


def exact_alpha_count(graph, core, outer):
    """Condition on layer zero, propagate around the 5-cycle, then close it.

    This enumerates core masks and sums ties; for each compatible sequence of
    masks there is a unique best choice of outsiders. Cost O(5 m 4^m) for
    m=q^2 lines. It uses no independence formula or maximizer templates.
    """
    m = len(core[0])
    weights = [layer_weights(graph, c, o) for c, o in zip(core, outer)]
    size = 1 << m
    full = size - 1
    rejected = -len(graph) * 6
    optimum = -1
    number = 0
    for first in range(size):
        values = [rejected] * size
        counts = [0] * size
        values[first], counts[first] = weights[0][first], 1
        for layer in range(1, 5):
            best, ways = subset_maxima(values, counts, m)
            values = [weights[layer][s] + best[full ^ s] for s in range(size)]
            counts = [ways[full ^ s] for s in range(size)]
        for last in range(size):
            if last & first:
                continue
            if values[last] > optimum:
                optimum, number = values[last], counts[last]
            elif values[last] == optimum:
                number += counts[last]
    return optimum, number


def check(q, h):
    graph, core, outer = construct(q, h)
    assert all(graph[v].bit_count() == h + 2 for c in core for v in c)
    assert all(graph[v].bit_count() == q for o in outer for v in o)
    assert all(connected_after_deletion(graph, v) for v in range(len(graph)))
    cycles = short_cycles(graph)
    marked = sorted(sum(1 << c[j] for c in core) for j in range(q**2))
    assert not cycles[3] and not cycles[4] and sorted(cycles[5]) == marked
    all_marked = sum(marked)
    for cycle in marked:
        other = all_marked ^ cycle
        assert all(not (graph[v] & other) for v in range(len(graph)) if cycle & (1 << v))
    alpha = 2 * q**2 + 3 * h * q
    maximizers = 5 if h < q else 11
    certificates = set()
    for j in range(32):
        if any(j & (1 << i) and j & (1 << ((i + 1) % 5)) for i in range(5)):
            continue
        chosen = [v for i in range(5) for v in (core[i] if j & (1 << i) else outer[i])]
        mask = sum(1 << v for v in chosen)
        assert all(not (graph[v] & mask) for v in chosen)
        if len(chosen) == alpha:
            certificates.add(mask)
    assert len(certificates) == maximizers
    exact = exact_alpha_count(graph, core, outer) if q <= 3 else None
    if exact is not None:
        assert exact == (alpha, maximizers)
    return (len(graph), len(cycles[3]), len(cycles[4]), len(cycles[5]), alpha,
            len(certificates), *(exact if exact is not None else ("-", "-")))


def replay_affine_fixtures():
    print("q h n C3 C4 C5 constructed_IS_size distinct_witnesses exact_alpha exact_maximizers")
    for q, h in [(2, 2), (3, 2), (3, 3), (5, 2), (5, 5), (7, 4)]:
        print(q, h, *check(q, h), flush=True)


def vertex_mask(items):
    return sum(1 << i for i in items)


def independent(graph, chosen):
    return all(not (graph[v] & chosen) for v in vertices(chosen))


def append_graph(result, graph):
    offset = len(result)
    result.extend(neighbors << offset for neighbors in graph)
    return offset


def trim(graph, h):
    available = (1 << len(graph)) - 1
    recorded = discarded = 0
    while True:
        v = next((i for i in vertices(available)
                  if (graph[i] & available).bit_count() < h), None)
        if v is None:
            break
        piece = ((1 << v) | graph[v]) & available
        assert 1 <= piece.bit_count() <= h
        recorded |= 1 << v
        discarded |= piece
        available ^= piece
    assert independent(graph, recorded)
    surviving = list(vertices(available))
    core = [vertex_mask(j for j, w in enumerate(surviving) if graph[v] & (1 << w))
            for v in surviving]
    assert all(row.bit_count() >= h for row in core)
    assert len(core) + discarded.bit_count() == len(graph)
    return core, recorded.bit_count(), discarded.bit_count()


def exact_witness(graph):
    remaining = (1 << len(graph)) - 1
    target = independence_number(graph)
    chosen = 0
    while remaining:
        bit = remaining & -remaining
        remaining ^= bit
        if 1 + independence_number(graph, remaining & ~graph[bit.bit_length() - 1]) == target:
            chosen |= bit
            remaining &= ~graph[bit.bit_length() - 1]
            target -= 1
    assert target == 0 and independent(graph, chosen)
    return chosen


def attachments(graph):
    """Unrooted DFS leaves, splitting off each degree-one root."""
    parent = {}
    special, regular = [], []
    components = 0
    for root in range(len(graph)):
        if root in parent:
            continue
        components += 1
        parent[root] = -1
        degree = {root: 0}
        stack = [(root, iter(vertices(graph[root])))]
        while stack:
            u, neighbors = stack[-1]
            v = next(neighbors, None)
            if v is None:
                stack.pop()
            elif v not in parent:
                parent[v] = u
                degree[u] += 1
                degree[v] = 1
                stack.append((v, iter(vertices(graph[v]))))
        leaves = [v for v in degree if degree[v] == 1]
        assert len(leaves) >= 2
        others = [v for v in leaves if v != root]
        assert independent(graph, vertex_mask(others))
        regular.extend(others)
        if root in leaves:
            special.append(root)
    return special, regular, components


def affine_certificate(graph, core, outer, q, h):
    # Every independent set satisfies x_u+x_v <= 1 for each incidence edge,
    # and has at most two vertices on each marked pentagon. Weight the former
    # by 1 and the latter inequalities by q-h: every vertex has coefficient q.
    coverage = [0] * len(graph)
    cap = 0
    all_core = vertex_mask(v for layer in core for v in layer)
    all_outer = vertex_mask(v for layer in outer for v in layer)
    assert all_core & all_outer == 0 and all_core | all_outer == (1 << len(graph)) - 1
    for u in vertices(all_outer):
        for v in vertices(graph[u] & all_core):
            coverage[v] += 1
            coverage[u] += 1
            cap += 1
    marked = []
    for pentagon in zip(*core):
        chosen = vertex_mask(pentagon)
        assert len(pentagon) == chosen.bit_count() == 5
        assert all(graph[v] & (1 << pentagon[(i + 1) % 5]) for i, v in enumerate(pentagon))
        assert independence_number(graph, chosen) == 2
        cap += 2 * (q - h)
        for v in pentagon:
            coverage[v] += q - h
        marked.append(chosen)
    witness = vertex_mask(v for i in range(5) for v in (core[i] if i in (0, 2) else outer[i]))
    assert q >= h and all(c == q for c in coverage)
    assert independent(graph, witness) and cap == q * witness.bit_count()
    assert witness.bit_count() == 2 * q * q + 3 * h * q
    return witness, marked


def articulation_free(graph):
    """Compute vertex cutpoints directly by a DFS low-link test."""
    parent, entered, low, count = [-1] * len(graph), [-1] * len(graph), [0] * len(graph), [0] * len(graph)
    entered[0] = 0
    visited = 1
    stack = [(0, iter(vertices(graph[0])))]
    while stack:
        u, neighbors = stack[-1]
        v = next(neighbors, None)
        if v is None:
            stack.pop()
            p = parent[u]
            if p >= 0:
                low[p] = min(low[p], low[u])
                if parent[p] != -1 and low[u] >= entered[p]:
                    return False
        elif entered[v] < 0:
            parent[v] = u
            count[u] += 1
            entered[v] = low[v] = visited
            visited += 1
            stack.append((v, iter(vertices(graph[v]))))
        elif parent[u] != v:
            low[u] = min(low[u], entered[v])
    return visited == len(graph) and count[0] <= 1


def check_assembly(name, original, r, q):
    a = independence_number(original)
    h = max(2, 1 + isqrt(a - 1))
    t = r.denominator
    core, picks, removed = trim(original, h)
    assert not short_cycles(original)[4] and picks <= a and removed <= h * picks
    core_witness = exact_witness(core)
    a0 = core_witness.bit_count()
    old = short_cycles(core)
    b0 = packing_number(core, old[5], True)
    roots, others, count = attachments(core)
    assert not old[4] and 2 * b0 <= a0 <= a
    core_cut = count == 1 and not articulation_free(core)
    assert core_cut == (name in {"bowtie", "petersen_bridge"})

    affine, centers, outside = construct(q, h)
    aw, pentagons = affine_certificate(affine, centers, outside, q, h)
    B = t * (b0 + q * q)
    required = r * B - t * (a0 + aw.bit_count())
    assert required.denominator == 1
    m = int(required)
    p = 5 if h == 2 else 7
    assert 2 * h < p < 4 * h and p in (5, 7)
    shifts = [j + 2 * p * ((j * (j - 1)) % p) for j in range(h)]
    width = max(shifts) + 1
    interval = 2 * t * (a + 2)
    assert m > 2 * interval + 2 * width + 2
    assert len({(x - y) % m for x in shifts for y in shifts if x != y}) == h * (h - 1)
    result = [0] * (2 * m)
    for i in range(m):
        for shift in shifts:
            add_edge(result, i, m + (i + shift) % m)
    # The zero-shift matching supplies the backbone upper certificate.
    assert all(result[i] & (1 << (m + i)) for i in range(m))
    witness = vertex_mask(range(m, 2 * m))
    first, second, triangles, fives = [], [], [], []
    for _ in range(t):
        offset = append_graph(result, core)
        witness |= core_witness << offset
        first.extend(v + offset for v in roots)
        second.extend(v + offset for v in others)
        triangles.extend(c << offset for c in old[3])
        fives.extend(c << offset for c in old[5])
        offset = append_graph(result, affine)
        witness |= aw << offset
        second.extend([offset + outside[0][0], offset + outside[0][1]])
        fives.extend(c << offset for c in pentagons)
    assert max(len(first), len(second)) <= interval
    sites = list(range(len(first))) + list(range(interval + width + 1, interval + width + 1 + len(second)))
    contacts = first + second
    assert len(set(contacts)) == len(contacts) and len(set(sites)) == len(sites)
    for j, (u, i) in enumerate(zip(contacts, sites)):
        for v, k in zip(contacts[:j], sites[:j]):
            if result[u] & (1 << v):
                assert not result[i] & result[k]
        add_edge(result, u, i)
    checked = short_cycles(result)
    assert sorted(checked[3]) == sorted(triangles) and not checked[4]
    assert sorted(checked[5]) == sorted(fives)
    packed = packing_number(result, checked[5], True)
    assert packed == B
    alpha = witness.bit_count()
    assert independent(result, witness)
    assert alpha == m + t * (a0 + aw.bit_count()) == r * packed
    dmin = min(row.bit_count() for row in result)
    dmax = max(row.bit_count() for row in result)
    assert h <= dmin <= dmax <= max(2 * a + 1, q + 1, h + 2)
    assert len(original) <= len(result) + removed and articulation_free(result)
    print(name, r, q, h, width, len(original), a, picks, removed, count, int(core_cut), b0, m,
          len(result), len(checked[3]), len(checked[4]), len(checked[5]), packed,
          alpha, dmin, dmax, sep="\t")


def replay_assemblies():
    def cycle(n, offset=0):
        return [(offset + i, offset + (i + 1) % n) for i in range(n)]

    petersen = cycle(5) + [(5 + i, 5 + (i + 2) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)]
    cases = [
        ("isolated", graph_from_edges(1, []), Fraction(5), 5),
        ("two_pentagons", graph_from_edges(10, cycle(5) + cycle(5, 5)), Fraction(5), 5),
        ("two_triangles_and_edge", graph_from_edges(8, cycle(3) + cycle(3, 3) + [(6, 7)]), Fraction(7, 2), 7),
        ("bowtie", graph_from_edges(5, cycle(3) + [(2, 3), (3, 4), (4, 2)]), Fraction(5), 5),
        ("five_isolates", graph_from_edges(5, []), Fraction(9), 5),
        ("two_petersen_and_isolate", graph_from_edges(21, petersen + [(x + 10, y + 10) for x, y in petersen]), Fraction(11, 2), 7),
        ("petersen_bridge", graph_from_edges(20, petersen + [(x + 10, y + 10) for x, y in petersen] + [(0, 10)]), Fraction(11, 2), 7),
        ("petersen_and_path", graph_from_edges(13, petersen + [(10, 11), (11, 12)]), Fraction(4), 11),
    ]
    print("name\tr\tq\th\tactual_width\tn\ta\ttrim_steps\tdiscarded\ttrimmed_components\tsingle_core_has_cut\tb0\tpart_m\torder\tC3\tC4\tC5\tpacking\talpha\tmin_degree\tmax_degree")
    for case in cases:
        check_assembly(*case)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--assembly", action="store_true",
                        help="check all eight minimum-degree assembly cases")
    if parser.parse_args().assembly:
        replay_assemblies()
    else:
        replay_affine_fixtures()


if __name__ == "__main__":
    main()
