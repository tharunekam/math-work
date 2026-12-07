"""Check the complete anchored Rule 30 return graph at times 0, 4, and 8."""
from collections import Counter


def extend(history, initial_second):
    first, second = 0, initial_second
    child = []
    for time, (west_first, west_second) in enumerate(history, start=1):
        child.append((first, second))
        first ^= west_first | west_second
        second ^= first | west_second
        if time in (4, 8) and first:
            return None
    return tuple(child)


def verify():
    root = ((0, 1),) * 8
    graph = {}
    todo = [root]
    while todo:
        state = todo.pop()
        if state in graph:
            continue
        graph[state] = []
        for bit in range(2):
            child = extend(state, bit)
            if child is not None:
                graph[state].append((bit, child))
                todo.append(child)
    assert len(graph) == 25

    live = set(graph)
    rounds = 0
    while True:
        keep = {state for state in live if any(target in live for _, target in graph[state])}
        if keep == live:
            break
        live = keep
        rounds += 1
    assert rounds == 3 and len(live) == 8 and root in live
    state = root
    bits = [1]
    seen = {}
    while state not in seen:
        seen[state] = len(bits) - 1
        allowed = [(bit, child) for bit, child in graph[state] if child in live]
        assert len(allowed) == 1
        bit, state = allowed[0]
        bits.append(bit)
    start = seen[state]
    period = len(bits) - 1 - start
    assert period == 5
    assert all(bit == int("10010"[i % 5]) for i, bit in enumerate(bits))

    layer = Counter({root: 1})
    visited = {}
    sizes = []
    while tuple(sorted(layer.items())) not in visited:
        visited[tuple(sorted(layer.items()))] = len(sizes)
        sizes.append(sum(layer.values()))
        next_layer = Counter()
        for state, count in layer.items():
            for _, child in graph[state]:
                next_layer[child] += count
        layer = next_layer
    assert visited[tuple(sorted(layer.items()))] == 5
    assert sizes == [1, 2, 4, 4, 4, 4, 4, 4, 2, 2]
    print("25 reachable histories, 8 live, unique infinite input (10010)^infinity, at most 4 prefixes")


if __name__ == "__main__":
    verify()
