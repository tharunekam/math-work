"""Check Tutte half-edge gadget normalization and odd-component counts."""
from itertools import combinations, product
from functools import cache
from random import Random
import json


def components(neighbors, keep):
    result = []
    while keep:
        wave = keep & -keep
        seen = 0
        while wave:
            seen |= wave
            extra = 0
            while wave:
                v = wave & -wave
                wave ^= v
                extra |= neighbors[v.bit_length() - 1]
            wave = extra & keep & ~seen
        keep ^= seen
        result.append(seen)
    return result


def bits(mask):
    while mask:
        bit = mask & -mask
        mask ^= bit
        yield bit.bit_length() - 1


def build(n, edges, demands):
    parent = [0] * n
    graph = []
    halves = [0] * n
    dummies = [0] * n
    for a, b in edges:
        i = len(graph)
        graph.extend([1 << (i+1), 1 << i])
        halves[a] |= 1 << i
        halves[b] |= 1 << (i+1)
        parent[a] |= 1 << b
        parent[b] |= 1 << a
    for v, p in enumerate(halves):
        for _ in range(p.bit_count() - demands[v]):
            i = len(graph)
            dummies[v] |= 1 << i
            graph.append(p)
        for i in bits(p):
            graph[i] |= dummies[v]
    return parent, graph, halves, dummies


def verify(n, edges, demands, samples=None):
    parent, graph, halves, dummies = build(n, edges, demands)
    full = (1 << len(graph)) - 1
    rng = Random(552)
    masks = range(full + 1) if samples is None else [rng.randrange(full + 1) for _ in range(samples)]
    memo = {}

    def odd(deleted):
        if deleted not in memo:
            memo[deleted] = sum(c.bit_count() % 2 for c in components(graph, full ^ deleted))
        return memo[deleted]

    for initial in masks:
        deleted = initial
        s = t = 0
        for v, (p, q) in enumerate(zip(halves, dummies)):
            if initial & p == p:
                s |= 1 << v
                restore = [q]
            elif initial & q == q:
                t |= 1 << v
                restore = [p]
            else:
                restore = [q, p]
            for mask in restore:
                for i in bits(deleted & mask):
                    after = deleted ^ (1 << i)
                    assert odd(after) >= odd(deleted) - 1
                    deleted = after
        u = ((1 << n) - 1) ^ (s | t)
        qf = sum((sum(demands[v] + (parent[v] & t).bit_count() for v in bits(c)) % 2)
                 for c in components(parent, u))
        dummies_s = sum(dummies[v].bit_count() for v in bits(s))
        edges_st = sum((parent[v] & t).bit_count() for v in bits(s))
        assert odd(deleted) == dummies_s + edges_st + qf
        factor_deficiency = qf - sum(demands[v] for v in bits(s)) + sum(
            demands[v] - (parent[v] & ~s).bit_count() for v in bits(t))
        assert odd(deleted) - deleted.bit_count() == factor_deficiency
        assert odd(initial) - initial.bit_count() <= factor_deficiency
    return dict(vertices=n, edges=len(edges), demands=demands,
                gadget_size=len(graph), initial_masks=len(masks),
                exhaustive=samples is None)


tests = [
    (3, list(combinations(range(3), 2)), [1, 1, 1], None),
    (4, [(0, 1), (1, 2), (2, 3), (3, 0)], [1, 1, 1, 1], None),
    (4, [(0, 1), (1, 2), (2, 3)], [0, 1, 1, 0], None),
    (4, list(combinations(range(4), 2)), [2, 2, 2, 2], None),
    (4, list(combinations(range(4), 2)), [1, 2, 2, 1], 4096),
    (4, [(0, 1), (1, 2)], [1, 1, 0, 0], None),
    (3, [(0, 1)], [1, 1, 0], None),
    (0, [], [], None),
]
def compare_criteria(n, edges):
    possibilities = set()
    for chosen in range(1 << len(edges)):
        degree = [0] * n
        for j in bits(chosen):
            a, b = edges[j]
            degree[a] += 1
            degree[b] += 1
        possibilities.add(tuple(degree))
    degree = [sum(v in edge for edge in edges) for v in range(n)]
    count = 0
    feasible = 0
    for demands in product(*(range(d+1) for d in degree)):
        parent, gadget, _, _ = build(n, edges, demands)

        @cache
        def matching(mask):
            if not mask:
                return True
            a = next(bits(mask))
            rest = mask ^ (1 << a)
            return any(matching(rest ^ (1 << b)) for b in bits(gadget[a] & rest))

        def cuts_hold():
            for labels in product(range(3), repeat=n):
                s, t, u = (sum(1 << i for i in range(n) if labels[i] == a)
                           for a in (0, 1, 2))
                qf = sum(sum(demands[v] + (parent[v] & t).bit_count() for v in bits(c)) % 2
                         for c in components(parent, u))
                supply = sum(demands[v] for v in bits(s)) + sum(
                    (parent[v] & ~s).bit_count() - demands[v] for v in bits(t))
                if supply < qf:
                    return False
            return True
        answer = demands in possibilities
        assert answer == matching((1 << len(gadget))-1) == cuts_hold()
        feasible += answer
        count += 1
    return count, feasible


checks = [0, 0, 0]
for n in range(5):
    complete = list(combinations(range(n), 2))
    for m in range(1 << len(complete)):
        count, feasible = compare_criteria(n, [complete[j] for j in bits(m)])
        checks[0] += 1
        checks[1] += count
        checks[2] += feasible
print(json.dumps(dict(normalization=[verify(*args) for args in tests],
                      all_labeled_graphs_through_4=checks[0],
                      all_admissible_demands=checks[1],
                      feasible_demands=checks[2]), indent=2))
