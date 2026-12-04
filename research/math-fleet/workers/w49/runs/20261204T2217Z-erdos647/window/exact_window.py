"""Exact divisor maxima for the 192 gcd classes forced by the Erdős 647 wheel."""
import argparse
import json
from itertools import product
from math import gcd, isqrt, prod

WHEEL_FACTORS = ((2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1))
WHEEL = prod(p ** e for p, e in WHEEL_FACTORS)


def first_primes(limit):
    primes = []
    for n in range(2, limit + 1):
        if all(n % p for p in primes if p <= isqrt(n)):
            primes.append(n)
    return primes


def class_maximum(limit, class_exponents):
    fixed = {p: e for (p, cap), e in zip(WHEEL_FACTORS, class_exponents) if e < cap}
    required = {p: cap for (p, cap), e in zip(WHEEL_FACTORS, class_exponents) if e == cap}
    fixed_factor = prod(p ** e for p, e in fixed.items())
    fixed_count = prod(e + 1 for e in fixed.values())
    # If X >= product of primes up to z, further distinct primes might be needed.
    # Build enough admissible primes that their product already exceeds X.
    ceiling = 64
    while True:
        primes = [p for p in first_primes(ceiling) if p not in fixed]
        if prod(primes) > limit:
            break
        ceiling *= 2
    best = (0, 0)
    nodes = 0

    def visit(index, max_exponent, number, count):
        nonlocal best, nodes
        nodes += 1
        if index >= len(required) and (count > best[0] or count == best[0] and number < best[1]):
            best = count, number
        p = primes[index]
        min_exponent = required.get(p, 1)
        for e in range(1, max_exponent + 1):
            number *= p
            if number > limit:
                break
            if e >= min_exponent:
                visit(index + 1, e, number, count * (e + 1))

    if fixed_factor <= limit:
        visit(0, limit.bit_length(), fixed_factor, fixed_count)
    return best[0], best[1], nodes


def summarize(limit):
    rows = {}
    for exponents in product(*(range(cap + 1) for _, cap in WHEEL_FACTORS)):
        divisor = prod(p ** e for (p, _), e in zip(WHEEL_FACTORS, exponents))
        count, number, nodes = class_maximum(limit, exponents)
        rows[divisor] = {'maximum_tau': count, 'least_attainer': number, 'search_nodes': nodes}
    upper = max(row['maximum_tau'] for row in rows.values())
    shifts = [k for k in range(1, upper - 2) if k + 2 < rows[gcd(WHEEL, k)]['maximum_tau']]
    return {
        'endpoint_upper_inclusive': limit,
        'wheel': WHEEL,
        'classes': len(rows),
        'global_tau_maximum': upper,
        'largest_shift_requiring_test': max(shifts, default=0),
        'shifts_requiring_test': len(shifts),
        'rows': rows,
    }


def verify_small(limit):
    counts = [0] * (limit + 1)
    for divisor in range(1, limit + 1):
        for n in range(divisor, limit + 1, divisor):
            counts[n] += 1
    expected = {}
    for n in range(1, limit + 1):
        key = gcd(WHEEL, n)
        if key not in expected or counts[n] > expected[key][0]:
            expected[key] = (counts[n], n)
    result = summarize(limit)
    for key, row in result['rows'].items():
        actual = (row['maximum_tau'], row['least_attainer'])
        assert actual == expected.get(key, (0, 0)), (key, actual, expected.get(key))
    return len(expected)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('limits', type=int, nargs='+')
    parser.add_argument('--check', type=int, default=100000)
    args = parser.parse_args()
    checked = verify_small(args.check)
    print(json.dumps({'brute_force_crosscheck': {'limit': args.check, 'populated_classes': checked},
                      'bounds': [summarize(n) for n in args.limits]}, indent=2))
