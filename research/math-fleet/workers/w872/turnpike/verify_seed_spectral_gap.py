"""Exact spectral gaps of unordered simple 4=4 seeds on four Bose--Chowla sets.

Run with Python 3.10+ and the adjacent verify_bose_insertions.py. The output
brackets the smallest affine-orthogonal eigenvalue of the seed Gram matrix
divided by q^4. Both tests at the bracket endpoints use exact integers.
"""

from collections import defaultdict
from itertools import combinations, combinations_with_replacement
from math import comb, gcd

from verify_bose_insertions import bose


DENOMINATOR = 1 << 20


def seed_gram(marks):
    q = len(marks)
    buckets = defaultdict(list)
    for subset in combinations(range(q), 4):
        buckets[sum(marks[i] for i in subset)].append(subset)

    gram = [[0] * q for _ in marks]
    seeds = 0
    for subsets in buckets.values():
        count = len(subsets)
        if count < 2:
            continue
        seeds += comb(count, 2)
        support = sorted(i for subset in subsets for i in subset)
        assert len(set(support)) == len(support)  # Triple uniqueness.
        # Sum of (u-v)(u-v)^T over unordered distinct incidence vectors
        # equals count * sum(u*u^T) - (sum u)(sum u)^T.
        for subset in subsets:
            for i, j in combinations_with_replacement(subset, 2):
                gram[i][j] += count
        for i, j in combinations_with_replacement(support, 2):
            gram[i][j] -= 1
    for i, j in combinations(range(q), 2):
        gram[j][i] = gram[i][j]
    assert sum(gram[i][i] for i in range(q)) == 8 * seeds
    assert all(sum(row) == 0 and sum(x*t for x, t in zip(row, marks)) == 0
               for row in gram)
    return seeds, gram


def compressed_forms(marks, gram):
    # Column j is orthogonal to the constants and marks, and its only
    # nonzero entry past the first two positions is in row j.
    columns = []
    for j in range(2, len(marks)):
        a, b, c = marks[j]-marks[1], marks[0]-marks[j], marks[1]-marks[0]
        divisor = gcd(a, b, c)
        columns.append([(0, a//divisor), (1, b//divisor), (j, c//divisor)])
    energy = [[sum(x*y*gram[i][j] for i, x in u for j, y in v)
               for v in columns] for u in columns]
    metric = [[sum(x*y for i, x in u for j, y in v if i == j)
               for v in columns] for u in columns]
    return energy, metric


def positive_definite(matrix):
    # Symmetric fraction-free Bareiss elimination. As long as the earlier
    # pivots are positive, each new pivot is the next leading principal
    # determinant. Sylvester's criterion permits a stop at the first failure.
    a = [row[:] for row in matrix]
    previous = 1
    for k in range(len(a)):
        pivot = a[k][k]
        if pivot <= 0:
            return False
        for i in range(k+1, len(a)):
            for j in range(i, len(a)):
                value = pivot*a[i][j] - a[k][i]*a[k][j]
                quotient, remainder = divmod(value, previous)
                assert remainder == 0
                a[i][j] = quotient
        previous = pivot
    return True


def gap_bracket(q):
    marks, _, _, _ = bose(q)
    seeds, gram = seed_gram(marks)
    energy, metric = compressed_forms(marks, gram)

    def above(numerator):
        shift = numerator * q**4
        return positive_definite([[DENOMINATOR*x-shift*y for x, y in zip(er, mr)]
                                  for er, mr in zip(energy, metric)])

    # The mean of the q-2 affine-complement eigenvalues bounds their minimum.
    divisor = (q-2)*q**4
    lo, hi = 0, (DENOMINATOR*8*seeds + divisor-1)//divisor
    assert above(lo) and not above(hi)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if above(mid):
            lo = mid
        else:
            hi = mid
    return seeds, lo, hi


if __name__ == "__main__":
    for q in (19, 31, 43, 61):
        seeds, lo, hi = gap_bracket(q)
        print(f"q={q}  seeds={seeds}  rank={q-2}  "
              f"{lo}/{DENOMINATOR} < gap/q^4 <= {hi}/{DENOMINATOR}")
