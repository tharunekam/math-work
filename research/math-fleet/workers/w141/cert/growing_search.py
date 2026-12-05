"""Look for a graph with at most 20 vertices, degree four, and no C4 or C8.

A state uses the vertices already encountered. Expanding a vertex chooses a
subset of the other named vertices, then introduces all of its remaining
neighbors as fresh vertices. No permutation test on the named vertices is used.
"""
import itertools
import json
import sys
from collections import Counter
from functools import lru_cache

MAX = int(sys.argv[1]) if len(sys.argv) > 1 else 20
counts = Counter()
by_vertices = Counter()
examples = []


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def path_ends(graph, start):
    forbidden = 0
    stack = [(start, 1 << start, 0)]
    while stack:
        tip, seen, depth = stack.pop()
        choices = graph[tip] & ~seen
        if depth in (2, 6):
            forbidden |= choices
        if depth < 6:
            stack.extend((v, seen | (1 << v), depth + 1) for v in vertices(choices))
    return forbidden


def extension(graph, vertex, old, fresh):
    adj = list(graph) + [0] * fresh
    for v in old:
        if (path_ends(adj, vertex) >> v) & 1:
            return None
        adj[vertex] |= 1 << v
        adj[v] |= 1 << vertex
    for v in range(len(graph), len(adj)):
        adj[vertex] |= 1 << v
        adj[v] |= 1 << vertex
    return tuple(adj)


def visit(graph):
    counts['states'] += 1
    by_vertices[len(graph)] += 1
    free = sum(1 << i for i, rows in enumerate(graph) if rows.bit_count() < 4)
    if free == 0:
        counts['completions'] += 1
        examples.append(graph)
        return
    choices = []
    for i in vertices(free):
        degree = graph[i].bit_count()
        legal = free & ~graph[i] & ~(1 << i) & ~path_ends(graph, i)
        slack = legal.bit_count() + MAX - len(graph) - (4 - degree)
        if slack < 0:
            counts['shortage_leaves'] += 1
            return
        choices.append((slack, i, legal, 4-degree))
    _, vertex, legal, missing = min(choices)
    available = list(vertices(legal))
    for n_old in range(max(0, missing + len(graph) - MAX), min(missing, len(available))+1):
        for old in itertools.combinations(available, n_old):
            child = extension(graph, vertex, old, missing - n_old)
            if child is None:
                counts['cycle_rejections'] += 1
            else:
                visit(child)


visit((0,))
print(json.dumps({'max_order': MAX, 'counts': counts, 'states_per_named_order': by_vertices,
                  'counterexamples': examples},sort_keys=True))
