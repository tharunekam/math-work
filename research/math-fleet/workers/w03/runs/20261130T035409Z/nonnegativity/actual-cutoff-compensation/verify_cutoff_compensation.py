#!/usr/bin/env python3
"""Narrow exact fixtures for the actual-cutoff block theorem.

The fixed degree list exercises proof edges and disjoint blocks; it is not
a search for new signs. All Ramanujan sums are computed from divisors.
An independent truncated Möbius product checks each full coefficient.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
from math import factorial, gcd, isqrt, prod
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
DEGREES = (2, 3, 4, 5, 8, 10)


def q(value):
    value = Fraction(value)
    return {"numerator": value.numerator, "denominator": value.denominator}


@cache
def factor(n):
    answer = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            a = 0
            while n % p == 0:
                n //= p
                a += 1
            answer.append((p, a))
        p += 1
    if n > 1:
        answer.append((n, 1))
    return tuple(answer)


@cache
def divisors(n):
    out = [1]
    for p, a in factor(n):
        out = [d * p ** j for d in out for j in range(a + 1)]
    return tuple(sorted(out))


@cache
def mobius(n):
    f = factor(n)
    return 0 if any(a > 1 for _, a in f) else (-1) ** len(f)


@cache
def primes(n):
    return tuple(p for p in range(2, n + 1)
                 if all(p % a for a in range(2, isqrt(p) + 1)))


@cache
def ramanujan(d, k):
    return sum(a * mobius(d // a) for a in divisors(gcd(d, k)))


def valuation(n, p):
    answer = 0
    while n % p == 0:
        n //= p
        answer += 1
    return answer


@cache
def full_modulus(n):
    return n * prod(primes(n))


@cache
def odd_modulus(n):
    odd = n
    while odd % 2 == 0:
        odd //= 2
    return odd * prod(p for p in primes(n) if p != 2)


@cache
def cutoff_modulus(n):
    return prod(p ** (valuation(n, p) + 1) for p in primes(n // 2))


@cache
def normalizer(modulus):
    return prod((Fraction(p + 1, p) for p, _ in factor(modulus)),
                start=Fraction(1))


@cache
def partitions(n, lower=1):
    if n == 0:
        return ((),)
    return tuple((a,) + tail for a in range(lower, n + 1)
                 for tail in partitions(n - a, a))


def cycle_denominator(parts):
    return prod(a ** m * factorial(m) for a, m in Counter(parts).items())


@cache
def contribution(modulus, parts):
    assert len(parts) >= 2 and len(parts) % 2 == 0
    moment = sum((Fraction(prod(ramanujan(d, a) for a in parts), d)
                  for d in divisors(modulus)), start=Fraction())
    return moment / normalizer(modulus) / cycle_denominator(parts)


@cache
def even_partitions(n):
    return tuple(p for p in partitions(n) if len(p) >= 2 and len(p) % 2 == 0)


@cache
def marker(n):
    if n == 1:
        return Fraction()
    return sum((parts.count(1) * contribution(full_modulus(n), parts)
                for parts in even_partitions(n)), start=Fraction())


def cyclotomic_series(d, n, orientation):
    values = [1] + [0] * n
    for a in divisors(d):
        if a > n:
            break
        exponent = orientation * mobius(d // a)
        if exponent == 1:
            old = values[:]
            values = [old[k] - (old[k - a] if k >= a else 0)
                      for k in range(n + 1)]
        elif exponent == -1:
            for k in range(a, n + 1):
                values[k] += values[k - a]
    return values


@cache
def coefficient(modulus, n):
    if n == 1:
        return Fraction()
    answer = Fraction()
    for d in divisors(modulus):
        forward = cyclotomic_series(d, n, 1)
        inverse = cyclotomic_series(d, n, -1)
        answer += Fraction(forward[n] + inverse[n], 2 * d)
    return answer / normalizer(modulus)


def full_fixture(n):
    old = cutoff_modulus(n)
    actual = full_modulus(n)
    upper = tuple(p for p in primes(n) if 2 * p > n)
    tuples = even_partitions(n)
    for parts in tuples:
        assert sum(parts.count(p) for p in upper) <= 1
    core = tuple(parts for parts in tuples if all(p not in parts for p in upper))
    r_old = sum((contribution(old, parts) for parts in core), start=Fraction())
    r_new = sum((contribution(actual, parts) for parts in core), start=Fraction())
    assert r_old == r_new
    rows = []
    new_total = negative_budget = Fraction()
    old_total = Fraction()
    for p in upper:
        small = n - p + 1
        block = tuple(parts for parts in tuples if p in parts)
        before = sum((contribution(old, parts) for parts in block), start=Fraction())
        after = sum((contribution(actual, parts) for parts in block), start=Fraction())
        w = marker(small)
        assert before == w / p
        assert after == before / (p + 1) == w / (p * (p + 1))
        assert after - before == -w / (p + 1)
        old_total += before
        new_total += after
        negative_budget += max(Fraction(), -w) / (p * (p + 1))
        rows.append({
            "prime": p, "marked_degree": small, "partition_count": len(block),
            "W": q(w), "before": q(before), "after": q(after),
            "correction": q(after - before),
        })
    old_coefficient = coefficient(old, n)
    actual_coefficient = coefficient(actual, n)
    assert old_coefficient == r_old + old_total
    assert actual_coefficient == r_old + new_total
    assert actual_coefficient == sum(
        (contribution(actual, parts) for parts in tuples), start=Fraction())
    h = n // 2
    coarse = sum((max(Fraction(), -marker(k))
                  for k in range(2, (n + 1) // 2 + 1)), start=Fraction())
    coarse /= (h + 1) * (h + 2)
    assert negative_budget <= coarse
    assert actual_coefficient >= r_old - negative_budget >= r_old - coarse
    return {
        "degree": n, "full_modulus": actual, "small_cutoff_modulus": old,
        "all_partition_count": len(partitions(n)),
        "even_partition_count": len(tuples), "core_partition_count": len(core),
        "core": q(r_old), "small_cutoff_coefficient": q(old_coefficient),
        "actual_coefficient_independently_from_mobius_product": q(actual_coefficient),
        "exact_negative_budget": q(negative_budget),
        "coarse_negative_budget": q(coarse), "prime_blocks": rows,
    }


@cache
def odd_fixture(m):
    n = 2 * m
    old, actual = odd_modulus(m), odd_modulus(n)
    upper = tuple(p for p in primes(n) if p != 2 and p > m)
    tuples = even_partitions(n)
    core = tuple(parts for parts in tuples if all(p not in parts for p in upper))
    r = sum((contribution(old, parts) for parts in core), start=Fraction())
    assert r == sum((contribution(actual, parts) for parts in core), start=Fraction())
    beta = negative_budget = Fraction()
    for p in upper:
        w = marker(n - p + 1)
        block = tuple(parts for parts in tuples if p in parts)
        assert sum((contribution(old, parts) for parts in block),
                   start=Fraction()) == w / p
        assert sum((contribution(actual, parts) for parts in block),
                   start=Fraction()) == w / (p * (p + 1))
        beta += w / (p * (p + 1))
        negative_budget += max(Fraction(), -w) / (p * (p + 1))
    assert coefficient(actual, n) == r + beta
    return r, beta, negative_budget


def main():
    expected_counts = {2: 2, 3: 3, 4: 5, 5: 7, 8: 22, 10: 42}
    assert all(len(partitions(n)) == expected_counts[n] for n in DEGREES)
    full = [full_fixture(n) for n in DEGREES]
    assert sum(row["all_partition_count"] for row in full) == 81

    quadratic = []
    for n in (2, 3, 4):
        actual = sum((parts.count(1) * contribution(full_modulus(n), parts)
                      for parts in even_partitions(n) if len(parts) == 2),
                     start=Fraction())
        expected = Fraction(1, (n - 1) * prod(p + 1 for p, _ in factor(n - 1)))
        assert actual == expected
        quadratic.append({"degree": n, "W_two": q(actual)})

    retained = (1, 3, 3, 3)
    assert not any(2 * p > 10 and p in retained for p in primes(10))
    retained_value = contribution(cutoff_modulus(10), retained)
    assert retained_value == contribution(full_modulus(10), retained) == Fraction(-5, 648)

    dyadic = []
    for base, endpoint in ((1, 1), (1, 2), (1, 3), (5, 1)):
        a0 = coefficient(odd_modulus(base), base)
        values = {j: odd_fixture((2 ** (j - 1)) * base)
                  for j in range(1, endpoint + 1)}
        r, beta, negative_budget = values[endpoint]
        scale = 3 * 2 ** endpoint
        exact_rhs = scale * (r + beta) - a0
        lower_rhs = scale * (r - negative_budget) - a0
        for j in range(1, endpoint):
            old_r, old_beta, old_negative = values[j]
            exact_rhs += 2 ** j * (old_r + old_beta)
            lower_rhs += 2 ** j * (old_r - old_negative)
        n = 2 ** endpoint * base
        lhs = scale * coefficient(full_modulus(n), n)
        assert lhs == exact_rhs and lhs >= lower_rhs
        dyadic.append({
            "odd_base": base, "endpoint_exponent": endpoint, "degree": n,
            "scaled_full_coefficient": q(lhs), "exact_rhs": q(exact_rhs),
            "accumulated_lower_bound_rhs": q(lower_rhs),
        })

    record = {
        "status": "PASS",
        "scope": "Fixed edge fixtures for the universal proof; no sign scan or Lean verification.",
        "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "fixed_degrees": list(DEGREES),
        "total_ordinary_partitions_enumerated_at_those_degrees": 81,
        "full_cutoff_fixtures": full,
        "quadratic_marker_fixtures": quadratic,
        "known_negative_partition_retained_in_actual_core": {
            "parts": list(retained), "degree": 10, "contribution": q(retained_value),
            "not_a_new_negative_aggregate_claim": True,
        },
        "dyadic_fixtures": dyadic,
    }
    output = HERE / "ACTUAL_CUTOFF_EXACT_RESULT.json"
    output.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    print(json.dumps({
        "status": "PASS", "fixed_degrees": list(DEGREES),
        "partitions": 81, "output": output.name,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
