#!/usr/bin/env python3
"""Bound the distinct primes required by the rectangular hypotheses of Erdős 203."""
import argparse
from array import array
import json
from math import gcd, isqrt


def ceil_div(x, y):
    return -((-x) // y)


def factor_table(limit):
    """The smallest prime factor at every index from 2 through limit."""
    factors = array("I", range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if factors[p] == p:
            for n in range(p * p, limit + 1, p):
                if factors[n] == n:
                    factors[n] = p
    return factors


def factors_of(n, factors):
    while n > 1:
        q = factors[n]
        yield q
        while n % q == 0:
            n //= q


def order(base, p, divisors):
    result = p - 1
    for q in divisors:
        while result % q == 0 and pow(base, result // q, p) == 1:
            result //= q
    return result


def small_primes(limit, axis_limit, scale):
    factors = factor_table(limit)
    buckets = {base: [[] for _ in range(axis_limit + 1)] for base in (2, 3)}
    for i in range(1, axis_limit + 1):
        buckets[3][i].append(2)
        if i % 2 == 0:
            buckets[2][i].append(3)
    weight = count = 0
    for p in range(5, limit + 1):
        if factors[p] != p:
            continue
        divisors = tuple(factors_of(p - 1, factors))
        a, b = (order(base, p, divisors) for base in (2, 3))
        weight += ceil_div(scale, a * b)
        count += 1
        for base, period in ((2, a), (3, b)):
            for i in range(period, axis_limit + 1, period):
                buckets[base][i].append(p)
    return buckets, count, weight


def log_floor(value, base):
    count = 0
    while value >= base:
        count += 1
        value //= base
    return count


def exceptional_groups(modulus, other, height):
    """Return the first order j of each prime support in the aggregate gcd."""
    power = product = 1
    for _ in range(height):
        power = power * other % modulus
        product = product * (power - 1) % modulus
    aggregate = gcd(modulus, product)
    if aggregate == 1:
        return
    power = 1
    remaining = aggregate
    for j in range(1, height + 1):
        power = power * other % aggregate
        common = gcd(remaining, power - 1)
        if common == 1:
            continue
        yield j, common
        # Remove every power of each prime appearing for the first time at j.
        divisor = common
        while divisor != 1:
            remaining //= divisor
            divisor = gcd(remaining, common)
        if remaining == 1:
            return
    raise ArithmeticError("unassigned prime factor of the aggregate gcd")


def screen(bound, cutoff, scale):
    assert bound >= 1 and cutoff >= 3 and scale >= 1
    axis = isqrt(bound)
    buckets, count, small_weight = small_primes(cutoff, axis, scale)
    groups = nontrivial = iterations = large_weight = 0
    for base, other in ((2, 3), (3, 2)):
        for i in range(1, axis + 1):
            modulus = base ** i - 1
            for p in buckets[base][i]:
                while modulus % p == 0:
                    modulus //= p
            if modulus == 1:
                continue
            height = bound // i
            iterations += height
            had_group = False
            for j, common in exceptional_groups(modulus, other, height):
                had_group = True
                groups += 1
                count_bound = log_floor(common, cutoff + 1)
                assert count_bound >= 1
                large_weight += count_bound * ceil_div(scale, i * j)
            nontrivial += int(had_group)
    weight = small_weight + large_weight
    def extra_required(num, den):
        return max(0, ceil_div((num * scale - den * weight) * (bound + 1), den * scale))
    return {
        "order_product_threshold": bound, "small_prime_cutoff": cutoff, "scale": scale,
        "small_primes_above_three": count, "small_weight_units": small_weight,
        "aggregate_product_iterations": iterations, "nontrivial_aggregate_gcds": nontrivial,
        "exceptional_groups": groups, "exceptional_weight_units": large_weight,
        "combined_weight_upper_units": weight,
        "minimum_large_primes_R1": extra_required(1, 1),
        "minimum_large_primes_R2_using_45_over_64": extra_required(45, 64),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order-limit", type=int, default=4_000_000)
    parser.add_argument("--small-prime-limit", type=int, default=100_000)
    parser.add_argument("--scale", type=int, default=100_000_000_000)
    args = parser.parse_args()
    print(json.dumps(screen(args.order_limit, args.small_prime_limit, args.scale), indent=2))
