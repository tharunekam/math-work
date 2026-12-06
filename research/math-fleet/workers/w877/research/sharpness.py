"""Finite checks for the marked-pentagon degree construction. Python 3.10+."""

from functools import cache
from itertools import combinations
from math import comb


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def construction(t, q):
    adjacency = []

    def new_vertex():
        adjacency.append(0)
        return len(adjacency) - 1

    def edge(u, v):
        assert u != v and not (adjacency[u] >> v) & 1
        adjacency[u] |= 1 << v
        adjacency[v] |= 1 << u

    def pentagon():
        cycle = [new_vertex() for _ in range(5)]
        for i, u in enumerate(cycle):
            edge(u, cycle[(i + 1) % 5])
        return cycle

    central = pentagon()
    center = central[0]
    marked = [central]
    for _ in range(q):
        group = [new_vertex() for _ in range(t)]
        for u in group:
            edge(center, u)
        for triple in combinations(group, 3):
            cycle = pentagon()
            marked.append(cycle)
            for u, pos in zip(triple, cycle):
                edge(u, pos)
    return adjacency, center, [sum(1 << u for u in cycle) for cycle in marked]


def short_cycles(adjacency):
    """Enumerate each unoriented simple cycle of lengths 3–5 exactly once."""
    cycles = {3: [], 4: [], 5: []}

    def extend(path, used):
        start, end = path[0], path[-1]
        if len(path) >= 3 and adjacency[end] & (1 << start) and path[1] < end:
            cycles[len(path)].append(used)
        if len(path) < 5:
            for u in vertices(adjacency[end] & ~used & ~((1 << (start + 1)) - 1)):
                extend((*path, u), used | (1 << u))

    for u in range(len(adjacency)):
        extend((u,), 1 << u)
    return cycles


def independence_number(adjacency, available=None):
    """Exact include-or-exclude search, splitting disconnected subgraphs."""
    @cache
    def solve(mask):
        if not mask:
            return 0
        component = frontier = mask & -mask
        while frontier:
            neighbors = 0
            for u in vertices(frontier):
                neighbors |= adjacency[u]
            frontier = neighbors & mask & ~component
            component |= frontier
        if component != mask:
            return solve(component) + solve(mask ^ component)
        v = max(vertices(mask), key=lambda x: (adjacency[x] & mask).bit_count())
        rest = mask ^ (1 << v)
        return max(solve(rest), 1 + solve(rest & ~adjacency[v]))

    return solve((1 << len(adjacency)) - 1 if available is None else available)


def packing_number(adjacency, cycles, require_anticomplete):
    """Solve the independent-set problem on the enumerated cycles' conflict graph."""
    conflict = [0] * len(cycles)
    for i, cycle in enumerate(cycles):
        forbidden = cycle
        if require_anticomplete:
            for v in vertices(cycle):
                forbidden |= adjacency[v]
        for j in range(i):
            if cycles[j] & forbidden:
                conflict[i] |= 1 << j
                conflict[j] |= 1 << i
    return independence_number(conflict)


def check(t, q):
    adjacency, center, marked = construction(t, q)
    n = len(adjacency)
    full = (1 << n) - 1
    packed = 0
    for cycle in marked:
        assert not packed & cycle
        packed |= cycle
    outside = full ^ packed
    ordinary = sum(1 << x for x in vertices(outside)
                   if all((adjacency[x] & cycle).bit_count() <= 1 for cycle in marked))
    assert ordinary == outside
    degree = (adjacency[center] & ordinary).bit_count()
    cycles = short_cycles(adjacency)
    assert not cycles[3] and not cycles[4]
    fives = cycles[5]
    assert len(set(fives)) == len(fives)
    assert set(marked) <= set(fives)
    mixed = set(fives) - set(marked)
    assert all(cycle & (1 << center) and any(cycle & old for old in marked[1:])
               for cycle in mixed)
    b = 1 + q * comb(t, 3)
    assert len(mixed) == 2 * (b - 1)
    disjoint = packing_number(adjacency, fives, False)
    anticomplete = packing_number(adjacency, fives, True)
    alpha = independence_number(adjacency)
    alpha_without_center = independence_number(adjacency, full ^ (1 << center))
    alpha_with_center = 1 + independence_number(adjacency, full & ~(1 << center) & ~adjacency[center])
    if n <= 15:
        brute = max(mask.bit_count() for mask in range(full + 1)
                    if all(not (adjacency[u] & mask) for u in vertices(mask)))
        assert alpha == brute
    assert disjoint == anticomplete == len(marked) == b
    assert alpha_with_center == 2 * b
    assert alpha_without_center == alpha == 2 * b + 2 * q
    assert degree == q * t
    return n, len(cycles[3]), len(cycles[4]), len(fives), disjoint, anticomplete, alpha, alpha - 2 * b, degree


if __name__ == "__main__":
    print("t q order C3 C4 C5 disjoint anticomplete alpha D marked_vertex_outside_degree")
    for t, q in [(3, 1), (3, 2), (4, 1), (4, 2), (5, 1), (5, 2), (6, 1)]:
        print(t, q, *check(t, q), flush=True)
