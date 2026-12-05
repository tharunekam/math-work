"""Verify the local neighborhood sampling moments by exact finite enumeration."""
from fractions import Fraction
from itertools import combinations
from math import comb, log


def cycle(n):
    return [{(i - 1) % n, (i + 1) % n} for i in range(n)]


def petersen():
    pairs = list(combinations(range(5), 2))
    return [{j for j, b in enumerate(pairs) if set(a).isdisjoint(b)} for a in pairs]


def circulant(n, distances):
    return [{(i + d) % n for d in distances} for i in range(n)]


def shearer(d):
    if d == 0:
        return 1.0
    if d == 1:
        return 0.5
    t = float(d)
    return (t * log(t) - t + 1) / ((t - 1) ** 2)


def verify(graph):
    vertices = set(range(len(graph)))
    assert all(v not in graph[v] and v in graph[u] for v in vertices for u in graph[v])
    edges = [(u, v) for u in vertices for v in graph[u] if u < v]
    assert all(graph[u].isdisjoint(graph[v]) for u, v in edges)
    best = (-1.0, None, None)
    tests = 0
    for v, neighborhood in enumerate(graph):
        outside = vertices - neighborhood - {v}
        d = len(neighborhood)
        c = {x: len(graph[x] & neighborhood) for x in outside}
        outside_edges = [(x, y) for x, y in edges if x in outside and y in outside]
        for q in range(d + 1):
            count = comb(d, q)

            def survives(cod):
                return Fraction(comb(d - cod, q), count)

            a = d - q + sum(survives(c[x]) for x in outside)
            b = sum(c[x] * survives(c[x]) for x in outside)
            b += sum(survives(c[x] + c[y]) for x, y in outside_edges)
            n_sum = m_sum = 0
            for sample in combinations(neighborhood, q):
                covered = set(sample) | {v}
                for z in sample:
                    covered.update(graph[z])
                residual = vertices - covered
                n_sum += len(residual)
                m_sum += sum(x in residual and y in residual for x, y in edges)
            assert a == Fraction(n_sum, count)
            assert b == Fraction(m_sum, count)
            score = q + (float(a) * shearer(2 * b / a) if a else 0.0)
            if score > best[0]:
                best = (score, v, q)
            tests += 1
    alpha = max(len(s) for q in range(len(graph) + 1) for s in combinations(vertices, q)
                if all(v not in graph[u] for u, v in combinations(s, 2)))
    assert best[0] <= alpha + 1e-9
    return tests, alpha, best


if __name__ == "__main__":
    examples = [("C5", cycle(5)), ("C11", cycle(11)), ("C17", cycle(17)), ("Petersen", petersen()),
                ("C13 distances ±1, ±5", circulant(13, [-5, -1, 1, 5]))]
    for name, graph in examples:
        tests, alpha, (bound, v, q) = verify(graph)
        print(f"{name}: {tests} vertex/sample-size pairs; alpha={alpha}; "
              f"best bound={bound:.6f} at v={v}, q={q}")
