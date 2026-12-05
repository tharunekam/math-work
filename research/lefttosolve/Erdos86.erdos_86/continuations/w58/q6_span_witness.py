"""Verify a six-cube witness and the least-direction slice criteria independently."""
from collections import Counter
from itertools import combinations
import sys


DEFAULT_Q6 = int("ef9669bfef6996bfef9669bf3ddedee55ee7e77cc77d7dd8", 16)


def edges(n):
    return [(v, v ^ (1 << d)) for d in range(n) for v in range(1 << n)
            if not v & (1 << d)]


def read_graph(n, mask):
    order = edges(n)
    if mask < 0 or mask.bit_length() > len(order):
        raise ValueError("mask exceeds cube edge count")
    return {edge for k, edge in enumerate(order) if mask & (1 << k)}


def face_sizes(n, graph):
    # Enumerate in vertex coordinates, with no matching data.
    for i, j in combinations(range(n), 2):
        for v in range(1 << n):
            if v & ((1 << i) | (1 << j)):
                continue
            x, y, z = v ^ (1 << i), v ^ (1 << j), v ^ (1 << i) ^ (1 << j)
            sides = [(v, x), (v, y), (x, z), (y, z)]
            yield (v, i, j), sum(side in graph for side in sides)


def split(n, graph, d):
    a, b, rungs = set(), set(), set()
    def delete_bit(x):
        return (x & ((1 << d) - 1)) | ((x >> (d + 1)) << d)
    for u, v in graph:
        if (u ^ v) == 1 << d:
            rungs.add(delete_bit(u))
        else:
            side = b if u & (1 << d) else a
            side.add((delete_bit(u), delete_bit(v)))
    return a, b, rungs


def join(n, lower, upper, rungs):
    shift = 1 << (n - 1)
    return set(lower) | {(x + shift, y + shift) for x, y in upper} | {(x, x + shift) for x in rungs}


def local_replay():
    n = 3
    direction = [(u ^ v).bit_length() - 1 for u, v in edges(n)]
    square_free = empty_cases = least_axes = 0
    for mask in range(1 << len(direction)):
        graph = read_graph(n, mask)
        histogram = Counter(s for _, s in face_sizes(n, graph))
        counts = [sum((mask >> k) & 1 for k, t in enumerate(direction) if t == d) for d in range(n)]
        for d in range(n):
            a, b, r = split(n, graph, d)
            ah = Counter(s for _, s in face_sizes(n - 1, a))
            bh = Counter(s for _, s in face_sizes(n - 1, b))
            criteria = not (ah[4] or bh[4] or any(u in r and v in r for u, v in a & b))
            empty = ah[0] or bh[0] or any(
                u not in r and v not in r and (u,v) not in a | b for u,v in edges(n-1))
            assert criteria == (histogram[4] == 0)
            assert bool(empty) == (histogram[0] > 0)
            if not criteria or counts[d] != min(counts):
                continue
            least_axes += 1
            target = len(graph)
            assert len(r) == target - len(a) - len(b)
            assert len(a) + len(b) >= (target*(n-1) + n-1)//n
            for j in range(n-1):
                assert sum((u ^ v) == 1 << j for u,v in a) + sum(
                    (u ^ v) == 1 << j for u,v in b) >= len(r)
        if not histogram[4]:
            square_free += 1
            empty_cases += bool(histogram[0])
    return square_free, empty_cases, least_axes


def verify(graph):
    h = Counter(s for _, s in face_sizes(6, graph))
    assert sum(h.values()) == 240
    if h[4] or not h[0]:
        raise ValueError("the graph contains a full square or has no empty face")
    ds = [sum((x ^ y) == 1 << d for x, y in graph) for d in range(6)]
    first_empty = next(f for f, c in face_sizes(6, graph) if c == 0)
    mask = sum(1 << k for k, edge in enumerate(edges(6)) if edge in graph)
    print(f"Q6 mask {mask:048x}")
    print("edges", len(graph), "direction counts", *ds)
    print("faces with 0, 1, 2, 3, 4 present sides:", *(h[i] for i in range(5)))
    print("first empty face (lower vertex, two axes):", *first_empty)
    for d in range(6):
        if ds[d] == min(ds):
            a, b, r = split(6, graph, d)
            print("least axis", d, "facet sizes", len(a), len(b), "rungs", len(r))


if __name__ == "__main__":
    args = sys.argv[1:]
    if args and args[0] == "--facets" and len(args) == 4:
        a, b = (read_graph(5, int(t,16)) for t in args[1:3])
        sites = int(args[3], 16)
        if sites < 0 or sites.bit_length() > 32:
            raise ValueError("invalid rung mask")
        verify(join(6, a, b, (x for x in range(32) if sites & (1 << x))))
    elif len(args) <= 1:
        checked = local_replay()
        print("Q3 square-free graphs, those with an empty face, least axes tested:", *checked)
        verify(read_graph(6, int(args[0],16) if args else DEFAULT_Q6))
    else:
        raise SystemExit("usage: python q6_span_witness.py [hexmask | --facets lower upper rungs]")
