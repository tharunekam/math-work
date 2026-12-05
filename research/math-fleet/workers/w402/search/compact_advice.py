"""Little-endian integer fields and sorted-neighbor path ranks for the graph certificates."""
from compact_rows import edge


class Bits:
    def __init__(self):
        self.value = 0
        self.count = 0

    def put(self, value, width):
        if width < 0 or value < 0 or value.bit_length() > width:
            raise ValueError("a certificate field does not fit its assigned width")
        self.value |= value << self.count
        self.count += width

    def variable(self, value):
        if value < 0:
            raise ValueError("negative natural-number field")
        scale = 1 << ((value + 1).bit_length() - 1)
        width = scale.bit_length() - 1
        self.put(scale, width + 1)
        self.put(value + 1 - scale, width)


def path_number(graph, path):
    if len(path) < 2 or len(set(path)) != len(path):
        raise ValueError("a ranked path must have distinct endpoints and positions")
    n = max((max(link) for link in graph), default=-1) + 1
    last = path[-1]
    used = {path[0]}
    factor = 1
    rank = 0
    for previous, chosen in zip(path, path[1:-1]):
        choices = [v for v in range(n) if v != last and v not in used and edge(previous, v) in graph]
        rank += factor * choices.index(chosen)
        factor *= len(choices)
        used.add(chosen)
    if edge(path[-2],last) not in graph:
        raise ValueError("ranked path has no final edge")
    return rank


def expand_path(graph, start, last, n, length, rank):
    if length < 2 or rank < 0:
        raise ValueError("invalid path length or rank")
    path = [start]
    for _ in range(length - 2):
        choices = [v for v in range(n) if v != last and v not in path and edge(path[-1],v) in graph]
        if not choices:
            raise ValueError("path rank asks for an empty neighbor choice")
        rank, index = divmod(rank, len(choices))
        path.append(choices[index])
    if rank or edge(path[-1],last) not in graph:
        raise ValueError("path rank does not describe a complete path")
    return [*path,last]
