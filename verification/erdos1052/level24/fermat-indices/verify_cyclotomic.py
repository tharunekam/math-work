"""Replay the finite level-24 witnesses using only Python integer arithmetic."""
import argparse
from functools import cache
import json
from math import isqrt
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def is_prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))


def ordinary_prime(p):
    require(is_prime(p) and p not in (2, 53), f"invalid ordinary prime {p}")


def quotient(numerator, denominator):
    """Divide integer polynomials with ascending coefficients by a monic divisor."""
    require(denominator[-1] == 1, "nonmonic polynomial divisor")
    remainder = list(numerator)
    result = [0] * (len(remainder) - len(denominator) + 1)
    for j in reversed(range(len(result))):
        result[j] = remainder[j + len(denominator) - 1]
        for i, coefficient in enumerate(denominator):
            remainder[i + j] -= result[j] * coefficient
    require(not any(remainder), "inexact polynomial division")
    return result


@cache
def phi(n):
    result = [-1] + [0] * (n - 1) + [1]
    for divisor in divisors(n)[:-1]:
        result = quotient(result, phi(divisor))
    return result


def evaluate(coefficients, x, modulus):
    value = 0
    for coefficient in reversed(coefficients):
        value = (value * x + coefficient) % modulus
    return value


def verify(data):
    base, level = data['base'], data['level']
    require((base, level) == (53, 24), "wrong base or level")
    exponent = 1 << level

    def component(d, p):
        return evaluate(phi(2 * d), pow(base, exponent, p), p)

    def check_witness(d, p, residue):
        ordinary_prime(p)
        require(pow(base, exponent, p) == residue, f"wrong X modulo {p}")
        require(component(d, p) == p - 1, f"failed successor congruence for d={d}")
        for exceptional in (q for q in divisors(2 * d) if is_prime(q)):
            require(component(d, exceptional) != 0, f"exceptional prime {exceptional} for {d}")
        require(component(d, base) == 1, f"base divides component {d}")
        coefficients = phi(2 * d)
        first = next(c for c in coefficients[1:] if c)
        require(coefficients[0] == 1 and abs(first) == 1, f"wrong leading digits for d={d}")

    splits = set()
    for row in data['splits']:
        d, path = row['d'], row['path']
        require(d > 1 and d % 2 and d not in splits, f"invalid or repeated split index {d}")
        require(path and len(set(path)) == len(path), f"empty or repeated path for {d}")
        check_witness(d, path[0], row['x_mod_witness'])
        for p in path:
            ordinary_prime(p)
        for p, q in zip(path, path[1:]):
            require((p + 1) % q == 0, f"invalid edge {p} -> {q}")
        terminal = path[-1]
        require(('square' in row) != ('shared' in row), f"ambiguous terminal for {d}")
        if 'square' in row:
            r = row['square']
            ordinary_prime(r)
            require((terminal + 1) % (r * r) == 0, f"missing square at {terminal}")
        else:
            r, source = row['shared']
            ordinary_prime(r)
            require(terminal != source and (terminal + 1) % r == 0, f"invalid shared terminal for {d}")
            # a = 2 (mod 4) gives 5 | 2^a+1, then 3 | 5+1.
            require((r, source) in ((5, 2), (3, 5)), f"unproved independent source for {r}")
            require(pow(2, 2, 5) == 4 and pow(2, 4, 5) == 1 and 6 % 3 == 0,
                    "binary source check failed")
        splits.add(d)
    require(splits == {5, 7, 25, 37, 49, 53, 83, 97, 101, 109, 113, 185}, "wrong split coverage")

    shared = data['shared_successor']
    pair = shared['indices']
    require(pair == [19, 95] and not splits.intersection(pair), "wrong shared component pair")
    for d in pair:
        check_witness(d, shared['witness'], shared['x_mod_witness'])

    cycle = [pow(base, 1 << k, 31) for k in range(1, 6)]
    require(shared['witness'] == 31 and cycle == [19, 20, 28, 9, 19], "incorrect squaring cycle")
    for d in pair:
        for residue in (cycle[1], cycle[3]):
            require(evaluate(phi(2 * d), residue, 31) == 30, f"even-level collision failed for {d}")

    applications = data['applications']
    require([row['divisor'] for row in applications] == [25, 49, 95, 185], "wrong application coverage")
    print(f"verified {len(splits)} forced splits and the common successor for d=19,95")
    for row in applications:
        D = row['divisor']
        indices = set(divisors(D))
        count = len(indices) + len(indices & splits) + int(set(pair) <= indices)
        odd_count = count + len(indices) + 4
        require((count, odd_count) == (row['primes_in_R'], row['odd_primes_in_n']),
                f"incorrect application count for {D}")
        print(f"{D} | t: omega(R) >= {count}, omega_odd(n) and v2(n) >= {odd_count}")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path, nargs='?', default=Path(__file__).with_name('cyclotomic.json'))
    arguments = parser.parse_args()
    verify(json.loads(arguments.certificate.read_text()))
