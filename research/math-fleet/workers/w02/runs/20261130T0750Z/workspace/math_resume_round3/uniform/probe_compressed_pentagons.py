"""Exact check on the inequivalent mobile pentagons of the Grötzsch graph."""
from itertools import combinations


def groetzsch():
    edges = set()
    def add(u, v):
        edges.add(tuple(sorted((u, v))))
    for i in range(5):
        j = (i + 1) % 5
        add(i, j)
        add(5 + i, j)
        add(i, 5 + j)
        add(5 + i, 10)
    return tuple(frozenset(v for v in range(11) if tuple(sorted((u, v))) in edges)
                 for u in range(11))


def dihedral(cycle):
    return [{v: cycle[(i + step * j) % 5] for j, v in enumerate(cycle)}
            for i in range(5) for step in (1, -1)]


def pentagons(graph):
    for subset in combinations(range(len(graph)), 5):
        vertices = set(subset)
        if any(len(graph[v] & vertices) != 2 for v in subset):
            continue
        order = [subset[0]]
        while len(order) < 5:
            order.append(min((graph[order[-1]] & vertices) - set(order)))
        yield tuple(order)


def cycle_representatives(graph):
    actions = dihedral(range(5))
    representatives = {}
    for cycle in pentagons(graph):
        def lift(v, action):
            if v == 10:
                return v
            return (v // 5) * 5 + action[v % 5]
        orbit = {tuple(sorted(lift(v, action) for v in cycle)) for action in actions}
        key = min(orbit)
        if key not in representatives:
            representatives[key] = (cycle, len(orbit))
    return list(representatives.values())


def compression(graph, cycle):
    mobile = set(cycle)
    patch = {v for v in range(len(graph)) if v not in mobile and graph[v] & mobile}
    core = set(range(len(graph))) - patch
    states = [(v, None) for v in sorted(core)]
    for v in sorted(patch):
        fixed = (graph[v] & core) - mobile
        images = {tuple(sorted(fixed | {mapping[w] for w in graph[v] & mobile}))
                  for mapping in dihedral(cycle)}
        states.extend((v, image) for image in sorted(images))
    neighbors = [set() for _ in states]
    for i, (u, left) in enumerate(states):
        for j in range(i):
            v, right = states[j]
            if left is None:
                joined = (v in graph[u]) if right is None else u in right
            elif right is None:
                joined = v in left
            else:
                joined = v in graph[u] and set(left).isdisjoint(right)
            if joined:
                neighbors[i].add(j)
                neighbors[j].add(i)
    return states, neighbors


def coloring(graph, k, prescribed=None):
    assignment = list(prescribed) if prescribed is not None else [-1] * len(graph)
    if any(assignment[u] >= 0 and assignment[u] == assignment[v]
           for u in range(len(graph)) for v in graph[u]):
        return None
    def visit(remaining, used):
        if not remaining:
            return assignment.copy()
        available = {v: set(range(k)) - {assignment[w] for w in graph[v]}
                     for v in remaining}
        v = min(remaining, key=lambda w: (len(available[w]), -len(graph[w]), w))
        for color in sorted(available[v]):
            if color > used:
                break
            assignment[v] = color
            match = visit(remaining - {v}, max(used, color + 1))
            if match is not None:
                return match
        assignment[v] = -1
        return None
    remaining = {u for u, a in enumerate(assignment) if a < 0}
    return visit(remaining, 1 + max(assignment))


def main():
    graph = groetzsch()
    reps = cycle_representatives(graph)
    assert sum(count for _, count in reps) == len(list(pentagons(graph)))
    for cycle, count in reps:
        states, target = compression(graph, cycle)
        assert not any(target[u] & target[v] for u in range(len(target))
                       for v in target[u])
        core = {v for v, image in states if image is None}
        mobile = set(cycle)
        index = {state: i for i, state in enumerate(states)}
        for mapping in dihedral(cycle):
            lifted = []
            for v in range(len(graph)):
                if v in core:
                    state = (mapping.get(v, v), None)
                else:
                    fixed = (graph[v] & core) - mobile
                    moving = {mapping[w] for w in graph[v] & mobile}
                    state = (v, tuple(sorted(fixed | moving)))
                lifted.append(index[state])
            assert len(set(lifted)) == len(graph)
            assert all((v in graph[u]) == (lifted[v] in target[lifted[u]])
                       for u, v in combinations(range(len(graph)), 2))
        result = coloring(target, 4)
        if result:
            assert all(result[u] != result[v] for u in range(len(target)) for v in target[u])
        print(cycle, count, len(states), sum(map(len, target)) // 2,
              "4-colorable" if result else "requires at least five", result, flush=True)


if __name__ == "__main__":
    main()
