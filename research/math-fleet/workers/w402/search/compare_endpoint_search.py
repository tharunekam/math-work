"""Compare two exact endpoint computations on all retained physical graph-growth states."""
import json
from pathlib import Path
import sys

from check_growth_physical import inputs, members, replay
from geodesic_surplus import packed_rows


def component_domains(row, order, start):
    """Cover each simple path from start to a vertex by the blocks on their block-cut tree path."""
    number = [0] * order
    low = [0] * order
    stack = []
    blocks = []
    incident = [[] for _ in range(order)]
    clock = 0

    def visit(vertex, parent):
        nonlocal clock
        clock += 1
        number[vertex] = low[vertex] = clock
        for other in members(row[vertex]):
            if not number[other]:
                stack.append((vertex, other))
                visit(other, vertex)
                low[vertex] = min(low[vertex], low[other])
                if low[other] >= number[vertex]:
                    mask = 0
                    while True:
                        a, b = stack.pop()
                        mask |= (1 << a) | (1 << b)
                        if (a, b) == (vertex, other):
                            break
                    for a in members(mask):
                        incident[a].append(len(blocks))
                    blocks.append(mask)
            elif other != parent and number[other] < number[vertex]:
                stack.append((vertex, other))
                low[vertex] = min(low[vertex], number[other])

    visit(start, -1)
    used = set()
    domain = [0] * order
    domain[start] = 1 << start

    def extend(vertex):
        for block in incident[vertex]:
            if block in used:
                continue
            used.add(block)
            current = blocks[block] | domain[vertex]
            for other in members(blocks[block] & ~(1 << vertex)):
                domain[other] = current
                extend(other)

    extend(start)
    return domain


def compare(row, order, start, candidates, expected, stats):
    full = (1 << order) - 1
    pivot = 1 << start
    maximum = 3 if order < 8 else 7 if order < 16 else 15

    def expand(frontier, keep):
        outcome = 0
        for vertex in members(frontier):
            outcome |= row[vertex]
        return outcome & keep

    layers = [pivot]
    for _ in range(1, maximum):
        layers.append(expand(layers[-1], full & ~pivot))
    stats["cacheLayers"] += maximum - 1
    stats["states"] += 1
    reference = 0

    def original(at, used, remaining):
        stats["originalVisits"] += 1
        if not remaining:
            return bool(row[at] & pivot)
        return any(original(v, used | (1 << v), remaining - 1)
                   for v in members(row[at] & layers[remaining] & ~used))

    for vertex in members(candidates):
        stats["queries"] += 1
        for length in (3, 7, 15):
            if length > maximum:
                break
            if original(vertex, 1 << vertex, length - 1):
                reference |= 1 << vertex
                break

    domains = component_domains(row, order, start)
    result = expand(expand(row[start], full), candidates)
    metrics = stats["combined"]
    metrics["bitSteps"] += 2
    for length in (7, 15):
        if length > maximum:
            break
        missing = sum(1 << v for v in members(candidates & ~result)
                      if domains[v].bit_count() > length)
        if not missing:
            continue

        def backward():
            metrics["updates"] += 1
            domain = 0
            for v in members(missing):
                domain |= domains[v]
            reach = [missing]
            for _ in range(1, length):
                reach.append(expand(reach[-1], domain & ~pivot))
                metrics["layerSteps"] += 1
            return reach

        reach = backward()

        def search(at, used, remaining):
            nonlocal missing, result, reach
            metrics["visits"] += 1
            if remaining == 2:
                metrics["bitSteps"] += 1
                found = expand(row[at] & ~used & reach[1], missing & ~used)
                if found:
                    result |= found
                    missing &= ~found
                    if missing:
                        reach = backward()
                return
            for vertex in members(row[at] & ~used & reach[remaining - 1]):
                if not missing:
                    break
                if reach[remaining - 1] & (1 << vertex):
                    search(vertex, used | (1 << vertex), remaining - 1)

        search(start, pivot, length)

    if result != reference or result != expected & candidates:
        raise ValueError("three exact physical endpoint masks disagree")


def main(worker, distances):
    prior = json.loads((worker / "checker/endpoint-optimization.json").read_bytes())
    for distance in distances:
        stats = dict(states=0, queries=0, originalVisits=0, cacheLayers=0,
                     combined=dict(visits=0, updates=0, layerSteps=0, bitSteps=0))
        source, plan = inputs(worker, distance)
        replay(distance, source, plan, packed_rows(source),
               lambda *args: compare(*args, stats))
        if stats != prior["distances"][str(distance)]:
            raise ValueError(f"operation counts differ at distance {distance}")
        print(json.dumps({"distance":distance, **stats}), flush=True)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(), [int(a) for a in sys.argv[2:]] or range(2, 7))
