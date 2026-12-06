"""Replay clone-score identities and the rational perturbation cuts using integers only."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import ceil, floor
import json


def admitted(word, ordinary, arcs):
    values = frozenset(word)
    if len(values) == 3:
        return values in ordinary
    if len(values) == 1:
        return False
    repeated = next(v for v in values if word.count(v) == 2)
    return (repeated, next(iter(values - {repeated}))) in arcs


def ordinary_and_score(colors, ordinary, arcs):
    edges = sum(admitted(triple, ordinary, arcs) for triple in combinations(colors, 3))
    directions = sum((i, j) in arcs for i, j in permutations(colors, 2))
    return edges, 2 * edges + directions


def verify(n):
    verts = list(range(n))
    pairs = list(combinations(verts, 2))
    triples = list(combinations(verts, 3))
    fours = list(combinations_with_replacement(verts, 4))
    cases = endpoints = double_deletions = 0
    for status in product(range(3), repeat=len(pairs)):
        arcs = {(i, j) if a == 1 else (j, i) for (i, j), a in zip(pairs, status) if a}
        for mask in range(1 << len(triples)):
            edges = {frozenset(t) for k, t in enumerate(triples) if mask >> k & 1}
            if any(all(admitted(t, edges, arcs) for t in combinations(f, 3)) for f in fours):
                continue
            cases += 1
            e, base = ordinary_and_score(verts, edges, arcs)
            deg = [sum(i in t for t in edges) for i in verts]
            out = [sum(a == i for a, _ in arcs) for i in verts]
            inc = [sum(b == i for _, b in arcs) for i in verts]
            row = [2 * deg[i] + 2 * out[i] + inc[i] for i in verts]

            def codeg(i, j):
                return sum(i in t and j in t for t in edges)

            def both(i, j):
                return codeg(i, j) + ((i, j) in arcs) + ((j, i) in arcs)

            def skew(i, j):
                return int((j, i) in arcs) - int((i, j) in arcs)

            for i, j in permutations(verts, 2):
                colors = [v for v in verts if v != j] + [i]
                clone_e, clone_b = ordinary_and_score(colors, edges, arcs)
                assert clone_e == e + deg[i] - deg[j] - codeg(i, j) + out[i] - ((i, j) in arcs)
                assert clone_b == base + row[i] - row[j] + out[i] + out[j] - 2 * both(i, j) + skew(i, j)
                endpoints += 1
                for k in verts:
                    if k <= j or k == i:
                        continue
                    trim = [v for v in colors if v != k]
                    trim_e, trim_b = ordinary_and_score(trim, edges, arcs)
                    face = frozenset((i, j, k)) in edges
                    assert trim_e == (e + deg[i] - deg[j] - deg[k] - codeg(i, j) - codeg(i, k)
                                      + codeg(j, k) + face + out[i] - ((i, j) in arcs) - ((i, k) in arcs))
                    assert trim_b == (base + row[i] - row[j] - row[k] + out[i] + out[j] + out[k]
                                      - 2 * both(i, j) - 2 * both(i, k) + 2 * both(j, k) + 2 * face
                                      + skew(i, j) + skew(i, k) - ((j, k) in arcs) - ((k, j) in arcs))
                    double_deletions += 1
    return dict(colors=n, legal_templates=cases, pair_transfers=endpoints,
                clone_and_two_deletions=double_deletions)


def rational_cuts():
    upper = Fraction(14993367693127837, 26880000000000000)
    tests = [(-3, 5, 3, 5), (-2, 3, 2, 3), (-3, 4, 7, 10), (-4, 5, 4, 5),
             (-1, 1, 1, 1), (-1, 1, 1, 1), (-1, 1, 4, 3), (-1, 1, 2, 1)]
    rows = []
    for d, (a, b, c, e) in enumerate(tests, start=2):
        def threshold(t):
            return (upper * (16 + t)**3 / 3 - 759 - d * t*t) / t
        lo, hi = Fraction(a, b), Fraction(c, e)
        rows.append([d, str(lo), str(hi), ceil(threshold(lo)), floor(threshold(hi))])
    assert floor(8 * (upper * 4096 / 3 - 759)) == 20
    return rows


if __name__ == "__main__":
    print(json.dumps({"clone_identity_replay": [verify(n) for n in range(2, 5)],
                      "conditional_one_vertex_cuts": rational_cuts()}, indent=2))
