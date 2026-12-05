from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb


def b3(row):
    triples = combinations_with_replacement(row, 3)
    return len(set(map(sum, triples))) == comb(len(row) + 2, 3)


def cost(row):
    return max(Fraction(x, i**3) for i, x in enumerate(row, 1))


def normalized_rows():
    rows = []
    for length in range(1, 6):
        for suffix in combinations(range(1, 15), length - 1):
            row = (0,) + suffix
            if b3(row):
                rows.append(row)
    return rows


def verify():
    rows = normalized_rows()
    checks = 0
    for prefix in rows:
        maximum = prefix[-1]
        for tail in rows:
            if len(tail) < 2:
                continue
            simple_r = 3 * maximum + 1
            scale = 4 * maximum + 3
            offset = 2 * maximum + 1 + (scale if len(prefix) >= 2 else 0)
            for r, modulus in [(simple_r, 3 * simple_r + 1), (offset, scale)]:
                row = prefix + tuple(r + modulus * x for x in tail)
                assert b3(row)
                assert cost(row) <= max(cost(prefix), modulus * cost(tail))
                checks += 1
    print(f'{len(rows)} normalized B3 rows; {checks} prefix-and-tail graft checks')


if __name__ == '__main__':
    verify()
