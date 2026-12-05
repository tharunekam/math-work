"""Exact one-coordinate extension of a binary affine direction template."""
import itertools
import json
import random


def direction(a, b, c):
    return tuple(sorted((a ^ b, a ^ c, b ^ c)))


def edge(graph, x, y):
    return graph[min(x, y), max(x, y)]


def lift(base, graph, n):
    """A crossing direction equals one unordered pair of outside-layer differences."""
    extended = dict(base)
    for x, y in itertools.combinations(range(n), 2):
        line = tuple(sorted((x ^ y, n | x, n | y)))
        extended[line] = graph[x, y]
    return extended


def tetra_formula(vertices, n, base, graph):
    lo = [v for v in vertices if v < n]
    hi = [v - n for v in vertices if v >= n]
    if len(lo) < len(hi):
        lo, hi = hi, lo
    if len(lo) == 4:
        return sum(base[direction(*t)] for t in itertools.combinations(lo, 3)) % 2
    if len(lo) == 3:
        return (base[direction(*lo)] +
                sum(edge(graph, x ^ hi[0], y ^ hi[0])
                    for x, y in itertools.combinations(lo, 2))) % 2
    a, b = lo
    c, d = hi
    return (edge(graph, a ^ c, b ^ c) ^ edge(graph, a ^ d, b ^ d) ^
            edge(graph, a ^ c, a ^ d) ^ edge(graph, b ^ c, b ^ d))


def audit(d, seed, exhaustive):
    n = 1 << d
    lower = sorted({direction(0, a, b) for a, b in itertools.combinations(range(1, n), 2)})
    pairs = list(itertools.combinations(range(n), 2))
    count = (1 << (len(lower) + len(pairs))) if exhaustive else 24
    rng = random.Random(seed)
    total = 0
    for step in range(count):
        bits = step if exhaustive else rng.getrandbits(len(lower) + len(pairs))
        base = {key: (bits >> i) & 1 for i, key in enumerate(lower)}
        graph = {key: (bits >> (i + len(lower))) & 1 for i, key in enumerate(pairs)}
        full = lift(base, graph, n)
        assert len(full) == (2 * n - 1) * (2 * n - 2) // 6
        for vertices in itertools.combinations(range(2*n), 4):
            direct = sum(full[direction(*s)] for s in itertools.combinations(vertices, 3)) % 2
            assert direct == tetra_formula(vertices, n, base, graph)
            total += 1
    return {"input_dimension": d, "output_dimension": d+1, "template_pairs": count,
            "exhaustive_templates": exhaustive, "tested_tetrahedra": total, "mismatches": 0}


if __name__ == "__main__":
    print(json.dumps([audit(2, 161, True), audit(3, 161, False)], indent=2))
