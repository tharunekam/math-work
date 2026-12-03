#!/usr/bin/env python3
"""Exact finite checks for the A086811 integrality review.

Standard library only. No network, repository mutations, theorem-prover claim,
or inference from the finite checks to the universal theorem.

Two coefficient algorithms are compared:
  (1) the truncated integral Mobius product;
  (2) its logarithmic derivative / Ramanujan-sum recurrence.

The partition test also checks every summand in the missing-prime involution,
including divisors with prime valuation >= 2, for the stated finite range.
"""

from collections import Counter
from math import prod
import argparse
import json


def primes_through(bound):
    sieve = [True] * (bound + 1)
    if bound >= 0:
        sieve[0] = False
    if bound >= 1:
        sieve[1] = False
    for p in range(2, bound + 1):
        if sieve[p]:
            for multiple in range(p * p, bound + 1, p):
                sieve[multiple] = False
    return [p for p in range(2, bound + 1) if sieve[p]]


def factor_small(value):
    factors = []
    p = 2
    while p * p <= value:
        if value % p == 0:
            exponent = 0
            while value % p == 0:
                value //= p
                exponent += 1
            factors.append((p, exponent))
        p += 1
    if value > 1:
        factors.append((value, 1))
    return tuple(factors)


def catalog_factorization(n):
    exponents = dict(factor_small(n))
    return tuple((p, exponents.get(p, 0) + 1) for p in primes_through(n))


def divisors_from_factors(factors):
    result = [(1, ())]
    for p, limit in factors:
        result = [
            (d * p**e, known + (((p, e),) if e else ()))
            for d, known in result
            for e in range(limit + 1)
        ]
    return sorted(result)


def mobius_quotient(d, factors, e):
    """mu(d/e), defined as zero if e does not divide d."""
    if d % e:
        return 0
    answer = 1
    for p, exponent in factors:
        remaining = exponent
        while e % p == 0:
            e //= p
            remaining -= 1
        if remaining >= 2:
            return 0
        if remaining == 1:
            answer = -answer
    assert e == 1
    return answer


def mobius_coefficients(d, factors, degree):
    return [0] + [mobius_quotient(d, factors, e) for e in range(1, degree + 1)]


def product_coefficients(mus, sign=1):
    degree = len(mus) - 1
    coefficients = [1] + [0] * degree
    for e in range(1, degree + 1):
        exponent = sign * mus[e]
        if exponent == 1:
            for k in range(degree, e - 1, -1):
                coefficients[k] -= coefficients[k - e]
        elif exponent == -1:
            for k in range(e, degree + 1):
                coefficients[k] += coefficients[k - e]
    return coefficients


def ramanujan_coefficients(mus, sign=1):
    degree = len(mus) - 1
    ramanujan = [0] * (degree + 1)
    for e in range(1, degree + 1):
        for k in range(e, degree + 1, e):
            ramanujan[k] += e * mus[e]
    coefficients = [1]
    for k in range(1, degree + 1):
        numerator = -sign * sum(
            ramanujan[j] * coefficients[k - j] for j in range(1, k + 1)
        )
        assert numerator % k == 0, (mus, sign, k, numerator)
        coefficients.append(numerator // k)
    return coefficients


def partitions(n, minimum=1):
    if n == 0:
        yield ()
    for part in range(minimum, n + 1):
        for remainder in partitions(n - part, part):
            yield (part,) + remainder


def local_coefficient(exponent, multiplicity):
    """Coefficient of Y^r in (1-Y)^z for z in {-1,0,1}."""
    assert exponent in (-1, 0, 1)
    if multiplicity == 0:
        return 1
    if exponent == -1:
        return 1
    if exponent == 0:
        return 0
    return -1 if multiplicity == 1 else 0


def partition_contribution(mus, partition):
    frequencies = Counter(partition)
    return sum(
        prod(local_coefficient(sign * mus[e], r) for e, r in frequencies.items())
        for sign in (1, -1)
    )


def coefficient_validation(bound):
    # OEIS's displayed terms for indices 1..35, used only as independent data.
    expected = [
        0, 3, 6, 16, 45, 126, 224, 1344, 684, 1116, 4752, 23760,
        56784, 286944, 164664, 281472, 2449224, 7371648, 27086400,
        160392960, 49635936, 68277888, 1049956992, 6077306880,
        1252224000, 3240801792, 2083408128, 4066530048, 35225729280,
        142745587200, 717382656000, 6279166033920, 2442775449600,
        2080906813440, 2251759104000,
    ]
    coefficient_checks = 0
    q_checks = 0
    values = {}
    base_cases = {}
    for n in range(2, bound + 1):
        factors = catalog_factorization(n)
        M = prod(p**e for p, e in factors)
        q_values = [p for p in primes_through(2 * n + 20) if p > n][:2]
        numerator = 0
        terms = []
        for d, dfactors in divisors_from_factors(factors):
            mus = mobius_coefficients(d, dfactors, n)
            plus = product_coefficients(mus, 1)
            minus = product_coefficients(mus, -1)
            assert plus == ramanujan_coefficients(mus, 1), (n, d, 1)
            assert minus == ramanujan_coefficients(mus, -1), (n, d, -1)
            coefficient_checks += 2 * (n + 1)
            for q in q_values:
                assert d % q != 0
                qmus = mobius_coefficients(d * q, dfactors + ((q, 1),), n)
                assert product_coefficients(qmus, 1) == minus, (n, d, q)
                q_checks += n + 1
            C = plus[n] + minus[n]
            numerator += (M // d) * C
            if n <= 4:
                terms.append([d, M // d, C])
        assert numerator % 2 == 0, (n, M, numerator)
        value = numerator // 2
        values[n] = value
        if n <= len(expected):
            assert value == expected[n - 1], (n, value, expected[n - 1])
        if n <= 4:
            base_cases[n] = {"M": M, "divisor_weight_C": terms, "b": value}
    return {
        "index_range": [2, bound],
        "coefficient_algorithm_comparisons": coefficient_checks,
        "q_normalization_coefficient_comparisons": q_checks,
        "values": values,
        "base_cases": base_cases,
    }


def partition_validation(bound):
    partition_count = pairing_checks = zero_checks = expansion_checks = 0
    for n in range(5, bound + 1):
        factors = catalog_factorization(n)
        M = prod(p**e for p, e in factors)
        divisor_data = divisors_from_factors(factors)
        mus = {d: mobius_coefficients(d, fs, n) for d, fs in divisor_data}
        expansion = dict.fromkeys(mus, 0)
        ps = [p for p in primes_through(n) if p != 2]
        assert sum(ps) > n
        for partition in partitions(n):
            partition_count += 1
            p = next(p for p in ps if all(e % p for e in partition))
            contribution = {
                d: partition_contribution(vector, partition) for d, vector in mus.items()
            }
            weighted = sum((M // d) * value for d, value in contribution.items())
            paired = 0
            for d in mus:
                expansion[d] += contribution[d]
                if d % (p * p) == 0:
                    assert contribution[d] == 0, (n, partition, p, d)
                    zero_checks += 1
                elif d % p:
                    assert d * p in mus
                    assert contribution[d] == contribution[d * p], (
                        n, partition, p, d,
                    )
                    paired += (p + 1) * (M // (p * d)) * contribution[d]
                    pairing_checks += 1
            assert weighted == paired
            assert weighted % 2 == 0
        for d, vector in mus.items():
            assert expansion[d] == (
                product_coefficients(vector, 1)[n]
                + product_coefficients(vector, -1)[n]
            ), (n, d)
            expansion_checks += 1
    return {
        "index_range": [5, bound],
        "partitions": partition_count,
        "pairing_equalities": pairing_checks,
        "higher_valuation_zero_checks": zero_checks,
        "partition_expansion_comparisons": expansion_checks,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=25)
    parser.add_argument("--partition-max-n", type=int, default=13)
    args = parser.parse_args()
    assert 5 <= args.partition_max_n <= args.max_n
    report = {
        "status": "PASS",
        "scope": "Finite exact arithmetic validation; not a universal or Lean proof.",
        "coefficient_validation": coefficient_validation(args.max_n),
        "partition_validation": partition_validation(args.partition_max_n),
        "n1_exception": {
            "raw_catalog_b_for_any_prime_q_gt_1": 1,
            "normalized_series_value_and_OEIS_value": 0,
        },
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
