"""Check an exact-integer sample of the five-position diagonal theorem."""
from collections import Counter
from itertools import product
from math import gcd
import json


def fibonacci_table(upper):
    fib = [0, 1]
    while len(fib) <= upper:
        fib.append(fib[-1] + fib[-2])
    return fib


def differences_gcd(values):
    return gcd(*(b - a for a, b in zip(values, values[1:])))


def smooth_part(value):
    for p in (2, 3):
        while value > 0 and value % p == 0:
            value //= p
    return value


def main():
    # Include starts 0 and 1, fixed linear index, and mixed parities of the stride.
    bound = 64
    fib = fibonacci_table(5 * bound + 24)
    counts = Counter()
    maximum = 0
    for s, t, h in product(range(bound + 1), repeat=3):
        shifts = [fib[s + h * k] + fib[t + 6 * k] ** 2 for k in range(5)]
        g = differences_gcd(shifts)
        if smooth_part(g) != 1:
            raise AssertionError((s, t, h, shifts, g))
        maximum = max(maximum, g)
        counts["all"] += 1
        if s >= 2 and t >= 2 and h % 6 == 0 and (s % 3 or t % 3):
            counts["admissible_fixed_residues"] += 1

    # Fixed h=12 means s=2t+d on each sampled diagonal. Here three values suffice
    # for q>5 by the quadratic invariant, and for q=5 by the degree-two formula.
    short = 0
    for s, t in product(range(bound + 1), repeat=2):
        shifts = [fib[s + 12 * k] + fib[t + 6 * k] ** 2 for k in range(3)]
        g = smooth_part(differences_gcd(shifts))
        if g != 1:
            raise AssertionError((s, t, shifts, g))
        short += 1

    # The variable-stride theorem permits q=2,3 or a prime divisor of F_(2b).
    # Repeated gcd removes prime powers without relying on factorization.
    variable = Counter()
    zero_stride_zero_gcd = 0
    for b in range(0, 25, 2):
        permitted = 6 * fib[2 * b]
        for s, t, h in product(range(25), repeat=3):
            shifts = [fib[s + h * k] + fib[t + b * k] ** 2 for k in range(5)]
            g = differences_gcd(shifts)
            variable["total"] += 1
            if s >= 2 and t >= 2 and h % 6 == 0 and b % 6 == 0 and (s % 3 or t % 3):
                variable["admissible_fixed_residue_tests"] += 1
            if b == 0:
                assert permitted == 0
                variable["zero_stride_vacuous"] += 1
                zero_stride_zero_gcd += int(g == 0)
                continue
            assert g > 0
            rem = g
            while (common := gcd(rem, permitted)) > 1:
                rem //= common
            if rem != 1:
                raise AssertionError((s, t, h, b, shifts, g, rem))

    # Four successive positions can coincide even when every pair is admissible.
    witness = [(fib[11 + 6 * k] + fib[6 + 6 * k] ** 2) % 5 for k in range(5)]
    assert witness == [3, 3, 3, 3, 0]

    print(json.dumps({
        "bounds_inclusive": {"s": [0, bound], "t": [0, bound], "h": [0, bound]},
        "five_position_tests": counts["all"],
        "admissible_fixed_residue_tests_within_total": counts["admissible_fixed_residues"],
        "largest_smooth_gcd_observed": maximum,
        "three_position_tests_at_linear_stride_12": short,
        "variable_stride_tests": dict(variable),
        "variable_even_b_inclusive": [0, 24],
        "variable_s_t_h_each_inclusive": [0, 24],
        "zero_stride_constant_samples": zero_stride_zero_gcd,
        "sharpness_witness_mod_5": witness,
        "all_pass": True,
    }, indent=2))


if __name__ == "__main__":
    main()
