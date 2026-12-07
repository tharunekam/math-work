"""Exact positivity check for the support partitions of the reciprocal equation."""
import itertools
import json
import math
from collections import Counter
from fractions import Fraction
from functools import lru_cache

# Exponents in (u1,v1,u2,v2), followed by the coefficient.
terms = [
    (0, 1, 1, 0, 1), (0, 1, -1, 0, 1),
    (0, -1, 1, 0, -1), (0, -1, -1, 0, -1),
    (1, 0, 0, 1, -1), (-1, 0, 0, 1, -1),
    (1, 0, 0, -1, 1), (-1, 0, 0, -1, 1),
]


def partitions(indices):
    if not indices:
        yield []
        return
    first, *rest = indices
    for partition in partitions(rest):
        yield [[first]] + partition
        for i, block in enumerate(partition):
            yield partition[:i] + [[first] + block] + partition[i + 1:]


def rational_rank(rows):
    basis = {}
    for row in rows:
        v = [Fraction(x) for x in row]
        for col in range(4):
            if not v[col]:
                continue
            if col not in basis:
                basis[col] = [x / v[col] for x in v]
                break
            v = [x - v[col] * y for x, y in zip(v, basis[col])]
    return len(basis)


@lru_cache(None)
def strictly_signed(block):
    # Substitute u1=A, v1=C, v2=CD, u2=ADB. Clear the Laurent denominator,
    # then expand each variable as 1 plus an independent positive real.
    monomials = []
    for index in block:
        u, v, w, z, sign = terms[index]
        monomials.append((u + w, w, v + z, w + z, sign))
    minimum = [min(t[i] for t in monomials) for i in range(4)]
    polynomial = Counter()
    for term in monomials:
        powers = [term[i] - minimum[i] for i in range(4)]
        for index in itertools.product(*(range(k + 1) for k in powers)):
            coefficient = math.prod(math.comb(k, j) for k, j in zip(powers, index))
            polynomial[index] += term[4] * coefficient
    coefficients = list(polynomial.values())
    return (min(coefficients) >= 0 and max(coefficients) > 0
            or max(coefficients) <= 0 and min(coefficients) < 0)


def verify():
    total = 0
    ranks = Counter()
    possible = Counter()
    for partition in partitions(list(range(8))):
        total += 1
        if any(len({terms[i][4] for i in block}) != 2 for block in partition):
            continue
        differences = [[terms[i][j] - terms[block[0]][j] for j in range(4)]
                       for block in partition for i in block[1:]]
        rank = rational_rank(differences)
        ranks[rank] += 1
        if any(strictly_signed(tuple(block)) for block in partition):
            continue
        assert rank == 4, partition
        pattern = '+'.join(map(str, sorted(map(len, partition))))
        possible[pattern] += 1
    assert total == 4140 and ranks == {2: 3, 3: 49, 4: 287}
    assert possible == {'3+5': 17, '4+4': 8, '2+3+3': 4, '2+6': 2, '8': 1}
    return {'all_partitions': total, 'mixed_by_rank': dict(sorted(ranks.items())),
            'remaining_by_block_size': dict(sorted(possible.items()))}


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2))
