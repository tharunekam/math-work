"""Joint carry/valuation counts for the governor-run transfer.

The word generating function counts p-unit quotients padded to a prescribed
ambient length. It does not count canonical digit representations. All finite
certificates below use integer recurrences; floating exponents are diagnostics.
This is ordinary mathematical auditing, not Lean or endpoint-existence proof.
"""

from collections import Counter
from functools import lru_cache
from math import isqrt, log, sqrt
from pathlib import Path
import hashlib
import json


def primes_below(bound):
    return [p for p in range(2, bound)
            if all(p % q for q in range(2, isqrt(p) + 1))]


def valuation(n, p):
    assert n > 0
    out = 0
    while n % p == 0:
        n //= p
        out += 1
    return out


def factorial_valuation(n, p):
    out = 0
    while n:
        n //= p
        out += n
    return out


def central_valuation(n, p):
    return factorial_valuation(2 * n, p) - 2 * factorial_valuation(n, p)


def carry_count(n, p):
    out = incoming = 0
    while n:
        n, digit = divmod(n, p)
        incoming = int(2 * digit + incoming >= p)
        out += incoming
    return out


def padded_coefficients(p, degree):
    """Coefficient a[m] for padded unit words of length+carry cost m."""
    assert p >= 2 and degree >= 0
    a = [0] * (degree + 1)
    if p == 2:
        if degree >= 2:
            a[2] = 1
        for k in range(3, degree + 1):
            a[k] = a[k - 1] + a[k - 2]
    else:
        assert p % 2 == 1
        h = (p - 1) // 2
        if degree >= 1:
            a[1] = h
        if degree >= 2:
            a[2] = h * (h + 2)
        for k in range(3, degree + 1):
            a[k] = h * a[k - 1] + p * a[k - 2]
    return a


def padded_cumulative(p, degree):
    return 0 if degree < 0 else sum(padded_coefficients(p, degree))


@lru_cache(None)
def cube_carry_histogram(p, digits):
    """Exact histogram for all 0<=n<p^digits, using a two-state digit DP."""
    assert p >= 2 and digits >= 0
    states = {(0, 0): 1}
    for _ in range(digits):
        nxt = Counter()
        for (incoming, carries), multiplicity in states.items():
            for digit in range(p):
                outgoing = int(2 * digit + incoming >= p)
                nxt[outgoing, carries + outgoing] += multiplicity
        states = nxt
    hist = [0] * (digits + 1)
    for (_outgoing, carries), multiplicity in states.items():
        hist[carries] += multiplicity
    assert sum(hist) == p ** digits
    return tuple(hist)


def depth_cutoff(width, p):
    """Least positive e0 with p^e0 > width-1."""
    e, power = 1, p
    while power <= width - 1:
        e += 1
        power *= p
    return e


def local_cube_bound(width, p, digits):
    kappa = factorial_valuation(width - 1, p)
    e0 = depth_cutoff(width, p)
    threshold = kappa + e0 - 1
    hist = cube_carry_histogram(p, digits)
    low = sum(hist[:threshold])
    word_limit = digits + kappa - 1
    word_count = padded_cumulative(p, word_limit)
    total = low + width * word_count
    return {
        "prime": p,
        "cube_digits": digits,
        "cube_upper_exclusive": p ** digits,
        "factorial_cost": kappa,
        "exact_valuation_cutoff": e0,
        "small_valuation_carry_threshold": threshold,
        "low_carry_cube_count": low,
        "padded_word_cost_limit": word_limit,
        "padded_word_cumulative_count": word_count,
        "local_uncapped_bound": total,
    }


def exception_bound(width, height):
    assert height >= width >= 1
    records = []
    for p in primes_below(width):
        digits, power = 1, p
        while power <= height:
            digits += 1
            power *= p
        records.append(local_cube_bound(width, p, digits))
    uncapped = sum(r["local_uncapped_bound"] for r in records)
    size = height - width + 1
    result = min(size, uncapped)
    return {
        "width": width,
        "height": height,
        "interval_size": size,
        "exception_bound": result,
        "uncapped_sum": uncapped,
        "relative_bound_decimal_diagnostic": format(result / size, ".12g"),
        "local_records": records,
    }


def audit():
    # A separate Legendre calculation checks every cube count in this table.
    max_digits = {2: 15, 3: 9, 5: 6, 7: 5, 11: 4, 13: 4, 17: 4, 19: 3}
    cube_cases = 0
    endpoint_comparisons = 0
    window_cases = 0
    single_records = []
    widths = (1, 2, 3, 5, 8, 12, 19)
    for p, limit in max_digits.items():
        for digits in range(1, limit + 1):
            bound = p ** digits
            central = [central_valuation(n, p) for n in range(bound)]
            values = [0] + [valuation(n, p) for n in range(1, bound)]
            actual = sum(central[n] < values[n] for n in range(1, bound))
            expected = padded_cumulative(p, digits - 1)
            assert actual == expected, (p, digits, actual, expected)
            direct_hist = Counter(central)
            assert tuple(direct_hist[k] for k in range(digits + 1)) == \
                cube_carry_histogram(p, digits)
            cube_cases += 1
            endpoint_comparisons += bound - 1
            if digits == limit or (p, digits) in ((2, 4), (3, 3)):
                single_records.append({"prime": p, "digits": digits,
                                       "height_exclusive": bound,
                                       "actual_failures": actual,
                                       "recurrence_count": expected})
            prefix = [0]
            for value in values[1:]:
                prefix.append(prefix[-1] + value)
            for width in widths:
                if width >= bound:
                    continue
                actual_window = sum(
                    central[n] < prefix[n] - prefix[n - width]
                    for n in range(width, bound)
                )
                upper = local_cube_bound(width, p, digits)["local_uncapped_bound"]
                assert actual_window <= upper, (width, p, digits, actual_window, upper)
                if width == 1:
                    assert actual_window == upper
                window_cases += 1

    # Distinguish padded words from canonical representations explicitly.
    direct_word_cases = 0
    word_limits = {2: 10, 3: 6, 5: 4, 7: 4, 11: 3, 13: 3, 17: 3, 19: 3}
    for p, degree in word_limits.items():
        counts = [0] * (degree + 1)
        for length in range(1, degree + 1):
            for q in range(1, p ** length):
                if q % p == 0:
                    continue
                carries = carry_count(q, p)
                assert carries == central_valuation(q, p)
                cost = length + carries
                if cost <= degree:
                    counts[cost] += 1
        assert counts == padded_coefficients(p, degree)
        direct_word_cases += 1
    assert padded_coefficients(2, 4) == [0, 0, 1, 1, 2]
    assert [n for n in range(1, 16)
            if central_valuation(n, 2) < valuation(n, 2)] == [4, 8]
    return {
        "exact_single_shift_cube_cases": cube_cases,
        "legendre_endpoint_comparisons": endpoint_comparisons,
        "exact_cube_histograms_checked": cube_cases,
        "whole_window_bound_cases": window_cases,
        "padded_word_coefficient_enumerations": direct_word_cases,
        "single_shift_records": single_records,
        "binary_padding_edge_case": {
            "ambient_digits": 4,
            "endpoints": [4, 8],
            "q": [1, 1],
            "padded_lengths": [2, 1],
            "costs": [3, 2],
        },
    }


def main():
    small = audit()
    records = [exception_bound(19, 10 ** exponent) for exponent in (12, 24, 48, 96)]
    growth = []
    for p in primes_below(19):
        h = (p - 1) / 2
        lam = (1 + sqrt(5)) / 2 if p == 2 else (h + sqrt(h * h + 4 * p)) / 2
        growth.append({"prime": p, "lambda_float_diagnostic": lam,
                       "sigma_float_diagnostic": log(lam) / log(p)})
    script = Path(__file__)
    result = {
        "status": "ordinary_exact_integer_audit_passed_not_Lean",
        "script_sha256": hashlib.sha256(script.read_bytes()).hexdigest(),
        "word_convention": "p-unit quotients padded to ambient length t=d-e; leading-zero extensions count distinct endpoints at fixed ambient d",
        "small_audit": small,
        "finite_height_certificates": records,
        "growth_diagnostics_only": growth,
        "exact_exponent_certificates": "SMALL_PRIME_GROWTH_EXACT_CERTIFICATES.json, independently authored by root",
        "catalog_closure_claimed": False,
        "endpoint_existence_claimed": False,
    }
    out = script.with_name("JOINT_CARRY_VALUATION_AUDIT.json")
    out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"audit": small,
                      "height_bounds": [{k: row[k] for k in ("height", "exception_bound", "relative_bound_decimal_diagnostic")}
                                        for row in records],
                      "growth_diagnostics_only": growth,
                      "output_path": str(out),
                      "output_sha256": hashlib.sha256(out.read_bytes()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
