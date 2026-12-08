"""Compare the modulo 11 formulas with independent cyclotomic divisor products."""

import argparse
from collections import Counter
from math import isqrt, prod


MODULUS = 11
ROOT = 53 % MODULUS


def component_values(limit, level):
    """Recover all odd-index Phi_(2d)(X) by X^m+1 = product over d|m."""
    x = pow(53, 2**level, MODULUS)
    values = [0] * (limit + 1)
    for d in range(1, limit + 1, 2):
        values[d] = (1 + pow(x, d, MODULUS)) % MODULUS
    for d in range(1, limit + 1, 2):
        inverse_factor = pow(values[d], -1, MODULUS)
        for multiple in range(3 * d, limit + 1, 2 * d):
            values[multiple] = values[multiple] * inverse_factor % MODULUS
    values[1] = values[1] * pow(2, -1, MODULUS) % MODULUS
    return values


def smallest_factors(limit):
    factors = list(range(limit + 1))
    for r in range(3, isqrt(limit) + 1, 2):
        if factors[r] == r:
            for d in range(r * r, limit + 1, 2 * r):
                if factors[d] == d:
                    factors[d] = r
    return factors


def prime_divisors(n, factors):
    result = []
    while n > 1:
        r = factors[n]
        result.append(r)
        while n % r == 0:
            n //= r
    return result


def initial_value(u):
    return (1 + pow(ROOT, u % 5, MODULUS)) % MODULUS


def predicted_value(level, n, primes):
    """Use the classification on an odd index coprime to 5."""
    if n == 1:
        return initial_value(2**level) * pow(2, -1, MODULUS) % MODULUS
    if any(r % 5 == 1 for r in primes):
        return 1
    h = n // prod(primes)
    u = 2**level * h % 5
    minus_one_prime = next((r for r in primes if r % 5 == 4), None)
    if minus_one_prime is not None:
        exponent = -u * prod(r - 1 for r in primes if r != minus_one_prime)
        return pow(ROOT, exponent % 5, MODULUS)
    if len(primes) == 1:
        return initial_value(primes[0] * u) * pow(initial_value(u), -1, MODULUS) % MODULUS
    b = sum(r % 5 == 3 for r in primes)
    v = pow(3, b, 5) * u % 5
    exponent = (-1)**b * (3 * v + 3 * pow(3, len(primes) - 2, 5) * v**2)
    result = pow(ROOT, exponent % 5, MODULUS)
    inactive = pow(3, len(primes) - 2 + b, 5) * u % 5 == 4
    assert (result == 1) == inactive
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-index", type=int, default=100_001)
    args = parser.parse_args()
    if args.max_index < 7:
        parser.error("--max-index must be at least 7")
    limit = args.max_index
    levels = range(4)
    direct = [component_values(limit, k) for k in levels]
    factors = smallest_factors(limit)
    classes = Counter()
    checks = 0
    for d in range(1, limit + 1, 2):
        n = d // 5 if d % 5 == 0 else d
        primes = prime_divisors(n, factors)
        active_levels = 0
        for k in levels:
            if d % 25 == 0:
                predicted = 1
            else:
                predicted = predicted_value(k, n, primes)
                if n != d:
                    predicted = pow(predicted, -1, MODULUS)
            actual = direct[k][d]
            if actual != predicted:
                raise AssertionError((d, k, actual, predicted))
            active_levels += actual != 1
            checks += 1
        classes[active_levels] += 1
    if set(classes) - {0, 3, 4}:
        raise AssertionError(classes)
    residue_24 = [direct[24 % 4][d] for d in (1, 5, 7)]
    assert residue_24 == [5, 9, 6]
    print(f"Verified {checks:,} exact component residues for odd indices through {limit:,}.")
    for count in (0, 3, 4):
        print(f"Active at {count} of four levels: {classes[count]:,} indices")
    print(f"Level 24 residues at d=1,5,7: {residue_24}")


if __name__ == "__main__":
    main()
