"""Exact ordered endpoint mixture versus the independent physical queue recursion."""
from fractions import Fraction as F
from itertools import product
from math import prod

from check_subboard_free_energy import transform


def mixture(k, m, n, mark):
    b = n - k
    x = [F(b + s, m) for s in range(k + 1)]
    d = [value / (mark + value) for value in x]
    options = []
    for j in range(1, k + 1):
        # k+1 denotes the mark at time zero, before every gap.
        row = [(k + 1, 1 - d[k]), (j, d[j])]
        row.extend((a, d[a] - d[a - 1]) for a in range(j + 1, k + 1))
        assert sum(weight for _, weight in row) == 1
        options.append(row)
    normalization = prod((b + s) * (1 - F(s, m)) for s in range(1, k + 1))
    total = F(0)
    for marks in product(*options):
        weight = prod(value for _, value in marks)
        for s in range(1, k + 1):
            occupied = sum(a <= s for a, _ in marks)
            assert occupied <= s
            rate = b + (1 + mark) * s - occupied * (mark + x[s])
            assert (b + s) * (1 - F(s, m)) <= rate <= b + (1 + mark) * s
            weight /= rate
        total += weight
    return normalization * total


if __name__ == '__main__':
    count = 0
    for k, mark in product(range(1, 5), [F(1, 13), F(1, 2), F(1), F(7, 4)]):
        for m, b in product(range(k + 1, k + 5), range(5)):
            n = k + b
            assert mixture(k, m, n, mark) == transform(k, m, n, -m * mark)
            count += 1
    print(f'{count} exact ordered endpoint mixtures match the physical recursion')
