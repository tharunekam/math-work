"""Exact finite checks for the balanced packing construction. Python 3.10+."""

from fractions import Fraction
from itertools import combinations

from sharpness import independence_number, packing_number, short_cycles, vertices


def add_edge(graph, u, v):
    assert u != v and not graph[u] & (1 << v)
    graph[u] |= 1 << v
    graph[v] |= 1 << u


def graph_from_edges(n, edges):
    graph = [0] * n
    for u, v in edges:
        add_edge(graph, u, v)
    return graph


def dfs_contacts(graph):
    seen = set()
    contacts = []
    for root in range(len(graph)):
        if root in seen:
            continue
        tree_degree = {}

        def visit(u):
            seen.add(u)
            tree_degree[u] = 0
            for v in vertices(graph[u]):
                if v not in seen:
                    visit(v)
                    tree_degree[u] += 1
                    tree_degree[v] += 1

        visit(root)
        if len(tree_degree) == 1:
            contacts.extend([root, root])
        else:
            contacts.extend(u for u, degree in tree_degree.items() if degree == 1)
    return contacts


def construct(original, a, b, r, p):
    n = len(original)
    assert p % r.denominator == 0 and (r - 2) * p >= 6
    k = p * a - b
    m = int(((r - 2) * p - 1) * a + 2 * b)
    graph = original + [0] * (2 * m + 5 * k)
    for i in range(2 * m):
        add_edge(graph, n + i, n + (i + 1) % (2 * m))
    for i, u in enumerate(dfs_contacts(original)):
        assert 4 * (i + 1) <= 2 * m
        add_edge(graph, u, n + 4 * i)
    pentagons = []
    for j in range(k):
        start = n + 2 * m + 5 * j
        for i in range(5):
            add_edge(graph, start + i, start + (i + 1) % 5)
        # Alternate adjacent and nonadjacent choices of attachment vertices.
        add_edge(graph, start, n + 2 * (j % m) + 1)
        add_edge(graph, start + 1 + (j % 4), n + 2 * ((j + 2) % m) + 1)
        pentagons.append(31 << start)
    return graph, k, m, pentagons


def connected_after_deletion(graph, removed):
    target = ((1 << len(graph)) - 1) ^ (1 << removed)
    seen = frontier = target & -target
    while frontier:
        neighbors = 0
        for u in vertices(frontier):
            neighbors |= graph[u]
        frontier = neighbors & target & ~seen
        seen |= frontier
    return seen == target


def elimination_alpha(graph):
    """Exact binary-variable elimination using a minimum-current-degree order.

    A factor records the optimum contribution of eliminated variables for each
    assignment on its surviving neighbors. Enforce each original edge when
    its earlier endpoint is eliminated. The running width is reported.
    """
    remaining = {u: set(vertices(neighbors)) for u, neighbors in enumerate(graph)}
    order = []
    while remaining:
        u = min(remaining, key=lambda v: (len(remaining[v]), v))
        bag = tuple(sorted(remaining.pop(u)))
        order.append((u, bag))
        for v in bag:
            remaining[v].update(bag)
            remaining[v].difference_update((u, v))

    rank = {u: i for i, (u, _) in enumerate(order)}
    factors = [[] for _ in graph]
    total = 0
    for u, bag in order:
        variables = (u, *bag)
        edge_mask = sum(1 << i for i, v in enumerate(variables) if graph[u] & (1 << v))
        rows = [i & 1 for i in range(1 << len(variables))]
        for scope, values in factors[u]:
            positions = [variables.index(v) for v in scope]
            for i in range(len(rows)):
                sub = sum(((i >> pos) & 1) << j for j, pos in enumerate(positions))
                rows[i] += values[sub]
        for i in range(1, len(rows), 2):
            if i & edge_mask:
                rows[i] = -len(graph)
        optimum = [max(rows[i], rows[i + 1]) for i in range(0, len(rows), 2)]
        if bag:
            factors[min(bag, key=rank.__getitem__)].append((bag, optimum))
        else:
            total += optimum[0]
    return total, max(len(bag) for _, bag in order)


def check(original, r=Fraction(4), p=3):
    n = len(original)
    old = short_cycles(original)
    assert not old[4]
    a = independence_number(original)
    b = packing_number(original, old[5], True)
    output, k, m, marked = construct(original, a, b, r, p)
    mask = (1 << n) - 1
    assert [neighbors & mask for neighbors in output[:n]] == original
    assert all(connected_after_deletion(output, v) for v in range(len(output)))
    cycles = short_cycles(output)
    assert sorted(cycles[3]) == sorted(old[3]) and not cycles[4]
    assert sorted(cycles[5]) == sorted(old[5] + marked)
    packed = packing_number(output, cycles[5], True)
    alpha, width = elimination_alpha(output)
    degree = max(neighbors.bit_count() for neighbors in output)
    degree_bound = max(max(neighbors.bit_count() for neighbors in original) + 1,
                       3, 2 + 2 * ((k + m - 1) // m))
    assert packed == p * a and alpha == r * packed and degree <= degree_bound
    assert len(output) == n + ((2 * r + 1) * p - 2) * a - b
    return (n, a, b, len(output), len(cycles[3]), len(cycles[4]), len(cycles[5]),
            packed, alpha, degree, width)


def main():
    print("name r p n a b order C3 C4 C5 packing alpha max_degree elimination_width")
    five = [(i, (i + 1) % 5) for i in range(5)]
    cases = [
        ("isolated", 1, [], Fraction(11, 5), 30),
        ("edge", 2, [(0, 1)], Fraction(4), 3),
        ("three_isolates", 3, [], Fraction(4), 3),
        ("triangle", 3, [(0, 1), (0, 2), (1, 2)], Fraction(5, 2), 12),
        ("star", 6, [(0, i) for i in range(1, 6)], Fraction(4), 3),
        ("two_triangles", 5, [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)],
         Fraction(4), 3),
        ("pentagon_tail_isolate", 7, five + [(2, 5)], Fraction(9, 2), 4),
        ("two_pentagons_edge", 10, five + [(u + 5, v + 5) for u, v in five] + [(0, 5)],
         Fraction(4), 3),
        ("two_pentagons_disjoint", 10, five + [(u + 5, v + 5) for u, v in five],
         Fraction(4), 3),
    ]
    for name, n, edges, r, p in cases:
        values = check(graph_from_edges(n, edges), r, p)
        print(name, r, p, *values)

    print("all_labeled_C4_free_inputs r=4 p=3")
    print("n inputs maximum_output_order maximum_elimination_width")
    for n in range(1, 5):
        pairs = list(combinations(range(n), 2))
        count = largest = width = 0
        for mask in range(1 << len(pairs)):
            graph = graph_from_edges(n, (pairs[i] for i in vertices(mask)))
            if short_cycles(graph)[4]:
                continue
            result = check(graph)
            count += 1
            largest = max(largest, result[3])
            width = max(width, result[-1])
        print(n, count, largest, width)


if __name__ == "__main__":
    main()
