"""Generate positive-edge refutations conditioned on the distance between the marks."""
import argparse
from collections import deque
import json
from pathlib import Path

from compact_rows import Compiler
from row_certificate import additional


def neighbors(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def breadth_first(graph, start):
    """Record least-length paths from one mark to each named vertex."""
    paths = {start: [start]}
    queue = deque([start])
    while queue:
        u = queue.popleft()
        for v in neighbors(graph[u]):
            if v not in paths:
                paths[v] = paths[u] + [v]
                queue.append(v)
    return paths


class GeodesicCompiler(Compiler):
    def __init__(self, order, distance, exact_two, fast):
        super().__init__(order, embeddings=True, fast=fast)
        self.distance = distance
        self.exact_two = exact_two

    def guards(self, graph):
        left = breadth_first(graph, 0)
        right = breadth_first(graph, 1)

        def witness(i, j):
            if self.exact_two:
                for mark, new in ((i, j), (j, i)):
                    if mark < 2 and graph[mark].bit_count() == 2:
                        return {"crowd": [mark, *neighbors(graph[mark]), new]}
            for u, v in ((i, j), (j, i)):
                if u in left and v in right and len(left[u]) + len(right[v]) - 1 < self.distance:
                    return {"route": left[u] + right[v][::-1]}
            return None

        return witness


def solve(order, distance, exact_two=False, fast=False):
    if not 1 <= distance < order <= 21:
        raise ValueError("expected a positive distance below the order bound")
    engine = GeodesicCompiler(order, distance, exact_two, fast)
    path = [0, *range(2, distance + 1), 1]
    graph = (0,) * len(path)
    for a, b in zip(path, path[1:]):
        graph = additional(graph, a, b)
    root = engine.visit(graph)
    rows, root = engine.reachable_from(root)
    return {"bound": order, "distance": distance, "exact_two": exact_two,
            "root": root, "rows": rows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int)
    parser.add_argument("distance", type=int)
    parser.add_argument("output", type=Path)
    parser.add_argument("--exact-two", action="store_true")
    parser.add_argument("--fast", action="store_true")
    args = parser.parse_args()
    result = solve(args.order, args.distance, args.exact_two, args.fast)
    args.output.write_text(json.dumps(result, separators=(",", ":")) + "\n")
    print(json.dumps({"bound": args.order, "distance": args.distance,
                      "exact_two": args.exact_two, "rows": len(result["rows"])}))
