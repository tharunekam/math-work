"""Exact intersection of two finite-field linear matroids on the same column set."""
from collections import deque

import numpy as np


def normal_form(columns, chosen, prime):
    """Row reduce chosen to identity. Remaining rows test each new column's independence."""
    matrix = np.array(columns, dtype=np.int16, copy=True) % prime
    for pos, col in enumerate(chosen):
        available = np.flatnonzero(matrix[pos:, col])
        if not len(available):
            raise ValueError("chosen set contains a dependent column")
        pivot = pos + int(available[0])
        matrix[[pos, pivot]] = matrix[[pivot, pos]]
        matrix[pos] = matrix[pos] * pow(int(matrix[pos, col]), -1, prime) % prime
        factors = matrix[:, col].copy()
        factors[pos] = 0
        nonzero = np.flatnonzero(factors)
        matrix[nonzero] = (matrix[nonzero] - factors[nonzero, None] * matrix[pos]) % prime
    independent = np.any(matrix[len(chosen):], axis=0)
    return matrix[:len(chosen)], independent


def rank(columns, prime):
    matrix = np.array(columns, dtype=np.int16, copy=True) % prime
    r = 0
    for j in range(matrix.shape[1]):
        rows = np.flatnonzero(matrix[r:, j])
        if not len(rows):
            continue
        p = int(rows[0]) + r
        matrix[[r, p]] = matrix[[p, r]]
        inv = pow(int(matrix[r, j]), -1, prime)
        new = np.flatnonzero(matrix[r+1:, j]) + r+1
        matrix[new, j:] = (matrix[new, j:] - (matrix[new, j, None] * inv) * matrix[r, j:]) % prime
        r += 1
        if r == matrix.shape[0]:
            break
    return r


def intersection(columns, primes=(2, 3)):
    h, size = columns.shape
    ground = set(range(size))
    chosen = set()
    paths = []
    # Incremental two-field greedy start avoids rebuilding the large tableau at each step.
    tables = [np.asarray(columns, dtype=np.int16).copy() % p for p in primes]
    for col in range(size):
        pos = len(chosen)
        if pos == h:
            break
        candidates = [np.flatnonzero(tab[pos:, col]) for tab in tables]
        if any(not p.size for p in candidates):
            continue
        for prime, tab, pivots in zip(primes, tables, candidates):
            pivot = pos + int(pivots[0])
            tab[[pos, pivot]] = tab[[pivot, pos]]
            tab[pos] = tab[pos] * pow(int(tab[pos, col]), -1, prime) % prime
            others = np.flatnonzero(tab[pos+1:, col]) + pos+1
            tab[others] = (tab[others] - tab[others, col, None] * tab[pos]) % prime
        chosen.add(col)
    greedy_size = len(chosen)
    while len(chosen) < h:
        ordered = sorted(chosen)
        outside = sorted(ground - chosen)
        a, afree = normal_form(columns, ordered, primes[0])
        b, bfree = normal_form(columns, ordered, primes[1])
        index = {v:i for i,v in enumerate(ordered)}
        source = [e for e in outside if afree[e]]
        parents = {e:None for e in source}
        queue = deque(source)
        end = None
        while queue and end is None:
            x = queue.popleft()
            if x in index:
                eligible = [e for e in outside if a[index[x], e] or afree[e]]
            else:
                if bfree[x]:
                    end = x
                    break
                eligible = [ordered[i] for i in np.flatnonzero(b[:, x])]
            for e in eligible:
                if e not in parents:
                    parents[e] = x
                    queue.append(e)
        if end is None:
            # Reachable outside columns are spanned over p2 by reachable chosen;
            # unreachable outside columns are spanned over p1 by unreachable chosen.
            right = sorted(parents)
            left = sorted(ground - set(right))
            ra = rank(columns[:,left], primes[0])
            rb = rank(columns[:,right], primes[1])
            assert ra + rb == len(chosen)
            return {'size':len(chosen),'basis':ordered,'greedy_size':greedy_size,
                    'augmentation_lengths':paths,'cut':{'left':left,'right':right,'ranks':[ra,rb]}}
        path = []
        while end is not None:
            path.append(end)
            end = parents[end]
        chosen.symmetric_difference_update(path)
        assert len(chosen) == len(ordered) + 1
        paths.append(len(path))
    basis = sorted(chosen)
    assert all(rank(columns[:,basis], p) == h for p in primes)
    return {'size':h,'basis':basis,'greedy_size':greedy_size,'augmentation_lengths':paths,'cut':None}
