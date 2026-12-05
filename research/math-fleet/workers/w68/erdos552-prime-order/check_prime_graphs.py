"""Exhaust prime orders up to seven, testing square-roots under a full cycle."""
from itertools import combinations
import json


def regular_graphs(p, k):
    adj = [0] * p
    def extend(i):
        if i == p:
            yield tuple(adj)
            return
        need = k - adj[i].bit_count()
        available = [j for j in range(i + 1, p) if adj[j].bit_count() < k]
        if not 0 <= need <= len(available):
            return
        for neighbors in combinations(available, need):
            for j in neighbors:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            yield from extend(i + 1)
            for j in neighbors:
                adj[i] ^= 1 << j
                adj[j] ^= 1 << i
    return extend(0)


def transitive_under_shift(p, matrix):
    return all(matrix[i][j] == matrix[(i+1)%p][(j+1)%p] for i in range(p) for j in range(p))


def run(p):
    values = {}
    for k in range(1, p):
        if p*k % 2:
            continue
        total = square_cyclic = c4_free = cyclic_leaves = 0
        for mask in regular_graphs(p, k):
            total += 1
            square = [[(a & b).bit_count() for b in mask] for a in mask]
            if transitive_under_shift(p, square):
                square_cyclic += 1
                adj = [[(a >> j) & 1 for j in range(p)] for a in mask]
                assert transitive_under_shift(p, adj)
            if all(square[i][j] <= 1 for i, j in combinations(range(p), 2)):
                c4_free += 1
                leave = [[int(i != j and square[i][j] == 0) for j in range(p)] for i in range(p)]
                if transitive_under_shift(p, leave):
                    cyclic_leaves += 1
                    assert k < 3
        values[k] = dict(labeled_graphs=total, shift_invariant_square=square_cyclic,
                         c4_free=c4_free, shift_invariant_leave=cyclic_leaves)
    return values


if __name__ == "__main__":
    print(json.dumps({p:run(p) for p in (3,5,7)}, indent=2))
