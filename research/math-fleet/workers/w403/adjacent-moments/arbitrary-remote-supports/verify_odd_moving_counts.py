"""Exact arithmetic checks for the unrestricted odd-terminal completion."""
from math import factorial
import hashlib
import json


def falling(n, length):
    return factorial(n) // factorial(n - length)


def moment(order, mask, width=9):
    rows = [1] * (width + 2)
    for exponent in range(1, width + 1):
        if mask & (1 << (exponent - 1)):
            for offset in range(width + 1 - exponent):
                d = order + offset
                rows[offset] += d * (1 << exponent) * rows[offset + 1]
    return rows[0]


def moment_direct(order, mask, width=9):
    weights = [1 << exponent for exponent in range(1, width + 1)
               if mask & (1 << (exponent - 1))]
    elementary = [1] + [0] * len(weights)
    for weight in weights:
        for degree in range(len(weights), 0, -1):
            elementary[degree] += weight * elementary[degree - 1]
    answer = 0
    coefficient = 1
    for degree, value in enumerate(elementary):
        answer += coefficient * value
        coefficient *= order + degree
    return answer


def verify():
    identity_checks = 0
    falling_checks = 0
    endpoint_count_checks = 0
    for K in range(2, 81):
        for b in range(41):
            N = K + b + 2
            left = N * (N - 1) - 2 * K * (N - K)
            right = (N - K) * (N - K - 1) + K * (K - 1)
            assert left == right and right > 0
            identity_checks += 1
            for c in range(b + 3):
                M = K - 1 + c
                numerator = falling(N, K)
                denominator = falling(M, K - 1)
                if N >= M + 2:
                    assert numerator * (N - K) >= denominator * N * (N - 1)
                    assert numerator > 2 * K * denominator
                    falling_checks += 1
                if numerator < 2 * K * denominator:
                    assert c == b + 2
                endpoint_count_checks += 1

    width = 9
    values = {}
    independent_moments = 0
    for order in [1, 3, *range(5, 68, 2)]:
        row = []
        for mask in range(1 << width):
            value = moment(order, mask, width)
            assert value == moment_direct(order, mask, width)
            row.append(value)
            independent_moments += 1
        assert len(set(row)) == len(row)
        values[order] = row
    canonical_difference_checks = 0
    for c_mask in range(1 << width):
        c = c_mask.bit_count()
        for b_mask in range(1 << width):
            if c == b_mask.bit_count() + 2:
                assert values[1][c_mask] != values[3][b_mask]
                canonical_difference_checks += 1
        if c_mask:
            assert values[3][c_mask] > values[1][c_mask]

    even_endpoints = 0
    equal_terminal_cases = 0
    for a in range(2, 65, 2):
        for b in range(2, 65, 2):
            lower = min(a + 1, b + 3)
            assert lower >= 3 and lower & 1
            if a == b + 2:
                equal_terminal_cases += 1
            else:
                assert lower & (lower - 1)
            even_endpoints += 1

    odd_gap_bounds = 0
    for A in range(4, 21):
        K = 1 << A
        for d in range(3, 101):
            assert K ** (d - 1) > 2 ** (d + 1)
            assert K ** (d - 1) > 2 ** (d - 1)
            odd_gap_bounds += 1

    digest = hashlib.sha256(
        json.dumps(values, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()
    return {
        "quadratic_identity_checks": identity_checks,
        "falling_factorial_comparisons": falling_checks,
        "gap_three_count_tests": endpoint_count_checks,
        "independently_reconstructed_moments": independent_moments,
        "canonical_difference_two_examples": canonical_difference_checks,
        "even_endpoint_pairs": even_endpoints,
        "equal_terminal_pairs": equal_terminal_cases,
        "large_odd_gap_integer_bounds": odd_gap_bounds,
        "moment_table_sha256": digest,
        "failures": 0,
    }


if __name__ == "__main__":
    print(json.dumps(verify(), sort_keys=True, indent=2))
