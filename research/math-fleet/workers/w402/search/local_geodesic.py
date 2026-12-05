"""Use degree three at every neighbor of either exceptional vertex."""
from geodesic_rows import GeodesicCompiler, neighbors


class LocalCompiler(GeodesicCompiler):
    def __init__(self, order, distance, fast=False):
        super().__init__(order, distance, True, fast)

    def guards(self, graph):
        previous = super().guards(graph)
        order = len(graph)

        def witness(i, j):
            prior = previous(i, j)
            if prior is not None:
                return prior
            for center, other in ((i, j), (j, i)):
                if center < 2:
                    continue
                mask = (graph[center] if center < order else 0) | (1 << other)
                marks = mask & 3
                if marks and mask.bit_count() >= 4:
                    mark = (marks & -marks).bit_length() - 1
                    first = list(neighbors(mask))[:4]
                    return {"full_neighbor": [mark, center, *first]}
            return None

        return witness
