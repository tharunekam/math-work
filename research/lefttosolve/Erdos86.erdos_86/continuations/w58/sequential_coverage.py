"""Check the matching cost and cumulative loss of sequential face coverage on Q3."""
from collections import Counter
from itertools import combinations, permutations


def matching_size(left, adjacency):
    matched = {}

    def augment(x, seen):
        for y in sorted(adjacency[x]):
            if y in seen:
                continue
            seen.add(y)
            if y not in matched or augment(matched[y], seen):
                matched[y] = x
                return True
        return False

    return sum(augment(x, set()) for x in left)


n = 3
vertices = list(range(1 << n))
directions = range(n)
edges = [(x, i) for i in directions for x in vertices if not x & (1 << i)]
bits = {edge: 1 << k for k, edge in enumerate(edges)}
faces = [(i, j, bits[x, i] | bits[x, j] | bits[x ^ (1 << j), i] | bits[x ^ (1 << i), j])
         for i, j in combinations(directions, 2) for x in vertices if not x & ((1 << i) | (1 << j))]


def cover_direction(graph, axis):
    sites = [x for x in vertices if not x & (1 << axis)]
    even = [x for x in sites if x.bit_count() % 2 == 0]
    arcs = {x: set() for x in sites}
    conflicts = {x: set() for x in even}
    for x in even:
        for j in directions:
            if j == axis:
                continue
            y = x ^ (1 << j)
            lo = min(x, y)
            retained = bool(graph & bits[lo, j]) + bool(graph & bits[lo | (1 << axis), j])
            if retained == 2:
                arcs[x].add(y)
                conflicts[x].add(y)
            if retained == 0:
                arcs[y].add(x)
    reach = {}
    for x in even:
        seen = {x}
        todo = [x]
        while todo:
            v = todo.pop()
            for y in arcs[v] - seen:
                seen.add(y)
                todo.append(y)
        reach[x] = {y for y in seen if y.bit_count() % 2 == 1}
    base_rank = matching_size(even, conflicts)
    covered_rank = matching_size(even, reach)
    fixed = graph & ~sum(bits[x, axis] for x in sites)
    mixed = [f for i, j, f in faces if axis in (i, j)]
    best = None
    for mask in range(1 << len(sites)):
        crossings = sum(bits[x, axis] for k, x in enumerate(sites) if mask & (1 << k))
        candidate = fixed | crossings
        if all(0 < (candidate & f).bit_count() < 4 for f in mixed):
            if best is None or candidate.bit_count() > best.bit_count():
                best = candidate
    assert best is not None
    assert (best ^ fixed).bit_count() == len(sites) - covered_rank
    penalty = covered_rank - base_rank
    assert 0 <= penalty and graph.bit_count() - best.bit_count() <= penalty
    return best, penalty


def main():
    from functools import lru_cache
    step = lru_cache(maxsize=None)(cover_direction)
    trajectories = Counter()
    graph_count = 0
    for graph in range(1 << len(edges)):
        if any((graph & f) == f for _, _, f in faces):
            continue
        graph_count += 1
        for order in permutations(directions):
            current = graph
            processed = set()
            cost = 0
            for axis in order[:-1]:
                current, penalty = step(current, axis)
                cost += penalty
                processed.add(axis)
                assert all((current & f) != f for _, _, f in faces)
                assert all(current & f for i, j, f in faces if i in processed or j in processed)
                k = n - len(processed)
                empty = sum(not (current & face) for _, _, face in faces)
                assert 8 * empty <= k * (k - 1) * (1 << n)
                squared = (4 * current.bit_count() - n * (1 << n)) ** 2
                assert squared <= (n + k * (k - 1)) * (1 << (2 * n))
            assert all(current & f for _, _, f in faces)
            assert graph.bit_count() - current.bit_count() <= cost
            # 4*(2*e/2^n - n/2)^2 <= n for every covered square-free graph.
            assert (4 * current.bit_count() - n * (1 << n)) ** 2 <= n * (1 << (2 * n))
            trajectories[cost] += 1
    assert graph_count == 2902 and sum(trajectories.values()) == 17412
    print("square-free inputs", graph_count)
    print("ordered trajectories", sum(trajectories.values()))
    print("cumulative matching penalties", sorted(trajectories.items()))


if __name__ == "__main__":
    main()
