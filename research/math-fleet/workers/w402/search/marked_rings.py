"""Check one case for the longest simple cycle that contains both degree-two marks."""
import ctypes

from compact_rows import Compiler
from geodesic_rows import neighbors
from row_certificate import additional


def seed_order(length, arc):
    remaining = iter(range(2, length))
    return [0 if j == 0 else 1 if j == arc else next(remaining) for j in range(length)]


def normalize_ring(ring):
    start = ring.index(0)
    cycle = ring[start:] + ring[:start]
    arc = cycle.index(1)
    if 2 * arc > len(cycle):
        cycle = [cycle[0], *reversed(cycle[1:])]
        arc = len(cycle) - arc
    mapping = [0, 1, *(v for v in cycle if v not in (0, 1))]
    return arc, mapping


def seed_graph(length, arc):
    if length == 0:
        if arc != 0:
            raise ValueError("the empty seed requires arc zero")
        return (0, 0)
    if length in (4, 8, 16) or not 2 <= arc <= length // 2:
        raise ValueError("invalid nonadjacent, non-dyadic ring seed")
    sequence = seed_order(length, arc)
    graph = (0,) * length
    for a, b in zip(sequence, sequence[1:] + sequence[:1]):
        graph = additional(graph, a, b)
    return graph


class RingCompiler(Compiler):
    def __init__(self, order, length, fast=False):
        super().__init__(order, embeddings=True, fast=fast)
        self.length = length
        words = ctypes.POINTER(ctypes.c_uint32)
        self.lib.longer_marked_cycle.argtypes = [words, ctypes.c_int, ctypes.c_int, ctypes.c_int,
                                                ctypes.POINTER(ctypes.c_int)]

    def guards(self, graph):
        order = len(graph)
        words = (ctypes.c_uint32 * order)(*graph)
        route = (ctypes.c_int * 21)()

        def witness(i, j):
            if {i, j} == {0, 1}:
                return {"adjacent_marks": True}
            for mark, new in ((i, j), (j, i)):
                if mark < 2 and graph[mark].bit_count() == 2:
                    return {"crowd": [mark, *neighbors(graph[mark]), new]}
            if j == order:
                return None
            length = self.lib.longer_marked_cycle(words, i, j, self.length, route)
            if length:
                p = list(route[:length])
                if length in (4, 8, 16):
                    return tuple(p)
                arc, _ = normalize_ring(p)
                if arc == 1:
                    return {"adjacent_marks": True}
                return {"advance": p}
            return None

        return witness
