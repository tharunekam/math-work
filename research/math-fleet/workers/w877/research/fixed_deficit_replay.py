"""Replay prescribed deficits and packing sizes, including intermediate sizes."""

from math import comb
from sharpness import construction, independence_number, packing_number, short_cycles, vertices


def prescribed_graph(deficit, packing):
    groups, odd = divmod(deficit, 2)
    assert groups >= 1 and packing >= groups + 1
    t = 3
    while 1 + groups * comb(t + 1, 3) <= packing:
        t += 1
    graph, center, marked = construction(t, groups)
    attachment = next(vertices(graph[center] & ~marked[0]))
    original_triples = len(marked) - 1
    padding = packing - len(marked)

    def vertex():
        graph.append(0)
        return len(graph) - 1

    def connect(x, y):
        assert x != y and not graph[x] & (1 << y)
        graph[x] |= 1 << y
        graph[y] |= 1 << x

    if odd:
        connect(center, vertex())
    for _ in range(padding):
        cycle = [vertex() for _ in range(5)]
        for i, x in enumerate(cycle):
            connect(x, cycle[(i + 1) % 5])
        connect(attachment, cycle[0])
        marked.append(sum(1 << x for x in cycle))
    return graph, marked, original_triples, t, padding


def verify(deficit, target):
    graph, marked, triples, t, padding = prescribed_graph(deficit, target)
    cycles = short_cycles(graph)
    assert not cycles[3] and not cycles[4]
    fives = cycles[5]
    assert len(set(fives)) == len(fives) == target + 2 * triples
    assert set(marked) <= set(fives)
    covered = 0
    for cycle in marked:
        assert not (cycle & covered)
        assert all(not (graph[v] & covered) for v in vertices(cycle))
        covered |= cycle
    outside = ((1 << len(graph)) - 1) ^ covered
    assert all((graph[v] & cycle).bit_count() <= 1
               for v in vertices(outside) for cycle in marked)
    disjoint = packing_number(graph, fives, False)
    anticomplete = packing_number(graph, fives, True)
    alpha = independence_number(graph)
    n = len(graph)
    assert disjoint == anticomplete == target
    assert alpha == 2 * target + deficit
    assert outside.bit_count() == n - 5 * target == t * (deficit // 2) + deficit % 2
    return deficit, target, t, padding, n, len(fives), disjoint, anticomplete, alpha, n - 5 * target


if __name__ == "__main__":
    print("D b t added_pentagons order C5 disjoint anticomplete alpha outside")
    for case in [(2, 2), (2, 4), (2, 7), (3, 3), (3, 8),
                 (4, 6), (4, 12), (5, 7), (5, 23), (6, 9), (7, 16)]:
        print(*verify(*case))
