"""Check the fixed-multiplier formulas against direct cyclotomic residues."""

import argparse
from itertools import product
from math import isqrt, prod


def direct_counts(limit, k):
    """Evaluate Phi_(2d) by successive removal of the proper-divisor factors."""
    x = pow(53, 2**k, 11)
    residues = [0] * (limit + 1)
    for d in range(1, limit + 1, 2):
        residues[d] = (1 + pow(x, d, 11)) % 11
    for d in range(1, limit + 1, 2):
        inverse = pow(residues[d], -1, 11)
        for m in range(3 * d, limit + 1, 2 * d):
            residues[m] = residues[m] * inverse % 11
    residues[1] = residues[1] * pow(2, -1, 11) % 11

    counts = [0] * (limit + 1)
    for d in range(1, limit + 1, 2):
        if d % 5 and residues[d] != 1:
            for t in range(d, limit + 1, 2 * d):
                counts[t] += 1
        if d % 5 and 5 * d <= limit:
            assert residues[d] * residues[5 * d] % 11 == 1
    return counts


def smallest_prime_table(limit):
    table = list(range(limit + 1))
    for r in range(3, isqrt(limit) + 1, 2):
        if table[r] == r:
            for t in range(r * r, limit + 1, 2 * r):
                if table[t] == t:
                    table[t] = r
    return table


def factor_classes(t, table):
    classes = []
    while t > 1:
        r = table[t]
        exponent = 0
        while t % r == 0:
            t //= r
            exponent += 1
        classes.append((r % 5, exponent))
    return classes


def coordinate_weight(residue, exponent):
    if exponent == 0:
        return 0
    return (exponent + 2 if residue == 2 else 3 * exponent + 3) % 4


def count_by_weights(classes, k):
    d4 = prod(e + 1 for r, e in classes if r == 4)
    coordinates = [(r, e) for r, e in classes if r in (2, 3)]
    d23 = prod(e + 1 for r, e in coordinates)
    weights = [1, 0, 0, 0]
    correction = int(k == 0)
    for residue, e in coordinates:
        histogram = [0] * 4
        for a in range(e + 1):
            histogram[coordinate_weight(residue, a)] += 1
        weights = [
            sum(weights[(j - shift) % 4] * histogram[shift] for shift in range(4))
            for j in range(4)
        ]
        singleton = (-k - 2 if residue == 2 else k - 1) % 4
        correction += sum(a % 4 == singleton for a in range(1, e + 1))
    assert sum(weights) == d23
    h = weights[(-k) % 4]
    m = d4 * d23 - h + correction
    if len(coordinates) < 2:
        assert m == d4 * d23
    else:
        assert m >= d4 * d23 - d23 // 2 + correction
    symmetric = any(r == 3 and e % 4 == 1 for r, e in coordinates)
    if symmetric:
        j = 0 if any(r == 2 and e % 2 for r, e in coordinates) else 2 ** sum(
            r == 3 and e % 2 == 1 for r, e in coordinates
        )
        assert (d23 + (-1)**k * j) == 4 * h
    return m, symmetric


def check_seven_halves():
    """Check the modular seed restriction and the reciprocal exponent minima."""
    allowed = [
        r for r in range(1, 11)
        if all((1 + (r - 1) * pow(2, -j, 11)) % 11 != 0 for j in range(9))
    ]
    assert allowed == [1, 6]
    power = [pow(6, j, 11) for j in range(10)]
    assert set(power) == set(range(1, 11))
    for u in range(1, 10):
        assert power.index(pow(power[u], -1, 11)) + u == 10


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-multiplier", type=int, default=50_001)
    options = parser.parse_args()
    limit = options.max_multiplier
    if limit < 5:
        parser.error("--max-multiplier must be at least 5")
    table = smallest_prime_table(limit)
    direct = [direct_counts(limit, k) for k in range(4)]
    comparisons = 0
    symmetric = 0
    for t in range(1, limit + 1, 2):
        factors = factor_classes(t, table)
        for k in range(4):
            m, has_symmetry = count_by_weights(factors, k)
            if m != direct[k][t]:
                raise AssertionError((t, k, m, direct[k][t]))
            comparisons += 1
            symmetric += has_symmetry
    for size in range(2, 17):
        factors = [(3, 1)] * size
        predicted = [2**(size - 1) + 1, 2**size, 2**(size - 1) + size, 2**size]
        assert [count_by_weights(factors, k)[0] for k in range(4)] == predicted
    # Include joint large exponents that the numerical multiplier cutoff omits.
    for r1, r2, e1, e2 in product((2, 3), (2, 3), range(1, 10), range(1, 10)):
        factors = [(r1, e1), (r2, e2)]
        for k in range(4):
            inactive = sum(
                (k + coordinate_weight(r1, a) + coordinate_weight(r2, b)) % 4 == 0
                for a in range(1, e1 + 1) for b in range(1, e2 + 1)
            )
            assert count_by_weights(factors, k)[0] == (e1 + 1) * (e2 + 1) - inactive
    check_seven_halves()
    print(f"{comparisons:,} exact fixed-t counts through odd t <= {limit:,}.")
    print(f"{symmetric:,} direct checks of the symmetry formula.")
    print("15 sharpness families, 1,296 extra weighted cases, and all paired seed residues passed.")


if __name__ == "__main__":
    main()
