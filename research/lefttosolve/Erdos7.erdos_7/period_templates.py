"""Exact digit-box upper bounds for nine odd-prime period templates."""

from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd, prod


PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29)
FIRST = tuple(3 * p for p in PRIMES[1:])


def support(n):
    return sum(1 << i for i, p in enumerate(PRIMES) if n % p == 0)


def semiprime_weight(n):
    return Fraction(1, prod(p - 1 for p in PRIMES if n % p == 0))


# One unit digit per prime. A bit records agreement with the compressed
# anchor digit. All other values give the same status for these anchors.
ATOMS = {
    bits: prod(Fraction(1 if bits >> i & 1 else p - 2, p - 1)
               for i, p in enumerate(PRIMES))
    for bits in range(1 << len(PRIMES))
}
assert sum(ATOMS.values()) == 1


@cache
def miss_probability(edges):
    return sum(mass for bits, mass in ATOMS.items()
               if all(bits & edge != edge for edge in edges))


def coprime_miss(n, earlier):
    compatible_edges = tuple(support(m) for m in earlier if gcd(n, m) == 1)
    return miss_probability(compatible_edges)


def first_row_bound():
    misses = []
    for choice in range(1 << len(FIRST)):
        left = prod(Fraction(p - 2, p - 1) for i, p in enumerate(PRIMES[1:])
                    if choice >> i & 1)
        right = prod(Fraction(p - 2, p - 1) for i, p in enumerate(PRIMES[1:])
                     if not choice >> i & 1)
        misses.append((left + right) / 2)
    return 1 - min(misses)


def anchor_bound():
    remaining = sorted((p*q for i, p in enumerate(PRIMES[1:], 1)
                        for q in PRIMES[i + 1:]),
                       key=lambda n: (-semiprime_weight(n), n))
    bound = first_row_bound()
    anchors = list(FIRST)
    for n in remaining:
        bound += semiprime_weight(n) * coprime_miss(n, anchors)
        anchors.append(n)
    assert len(anchors) == 36 and bound == Fraction(5211419, 9461760)
    return anchors, bound


def evaluate(squared, anchors, bound):
    total = Fraction(0)
    exponent_ranges = [range(3 if p == squared else 2) for p in PRIMES]
    mixed = 0
    for exponents in product(*exponent_ranges):
        if sum(e > 0 for e in exponents) < 2:
            continue
        n = prod(p**e for p, e in zip(PRIMES, exponents))
        w = Fraction(1, prod((p - 1)**e for p, e in zip(PRIMES, exponents)))
        mixed += 1
        total += w
        if n not in anchors:
            bound += w * coprime_miss(n, anchors)
    assert mixed == 757
    size = (squared - 1) * prod(p - 1 for p in PRIMES)
    cells = size * (1 - bound)
    assert cells.denominator == 1
    return total, bound, size, cells.numerator


if __name__ == "__main__":
    anchors, base = anchor_bound()
    print("squared_prime,raw_mass,coverage_upper_bound,box_size,missed_cells_lower_bound")
    for p in PRIMES:
        raw, upper, size, missed = evaluate(p, anchors, base)
        print(f"{p},{raw},{upper},{size},{missed}")
        assert upper < 1
