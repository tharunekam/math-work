"""Affine pentagon fixture for prime q. Standard library, Python 3.10+."""

from balanced_replay import add_edge, connected_after_deletion
from sharpness import short_cycles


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


if __name__ == "__main__":
    print("q h n C3 C4 C5 constructed_IS_size distinct_witnesses exact_alpha exact_maximizers")
    for q, h in [(2, 2), (3, 2), (3, 3), (5, 2), (5, 5), (7, 4)]:
        print(q, h, *check(q, h), flush=True)
