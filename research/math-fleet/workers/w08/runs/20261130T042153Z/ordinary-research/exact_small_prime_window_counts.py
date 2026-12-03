"""Exact local failure counts for descending windows by bounded digit DP.

Partitions endpoints by their unique high-valuation window term, or by a residue
with no such term. Initial carry0/1 is retained, so boundary carries are counted
exactly. Only the final union over different small primes is an upper bound.
"""

from collections import Counter
from functools import lru_cache
from pathlib import Path
import hashlib
import json

import joint_carry_valuation as base


@lru_cache(None)
def incoming_carry_histogram_up_to(x, p, initial_carry, unit):
    assert x >= 0 and p >= 2 and initial_carry in (0, 1)
    digits = []
    y = x
    while y:
        digits.append(y % p)
        y //= p
    if not digits:
        digits = [0]
    states = {(0, True, 0): 1, (1, True, 0): 1}
    for position in range(len(digits) - 1, -1, -1):
        bound_digit = digits[position]
        nxt = Counter()
        for (outgoing, tight, carries), ways in states.items():
            limit = bound_digit if tight else p - 1
            first = 1 if position == 0 and unit else 0
            for digit in range(first, limit + 1):
                for incoming in (0, 1):
                    if int(2 * digit + incoming >= p) != outgoing:
                        continue
                    nxt[incoming, tight and digit == bound_digit,
                        carries + outgoing] += ways
        states = nxt
    histogram = [0] * (len(digits) + 1)
    for (incoming, _tight, carries), ways in states.items():
        if incoming == initial_carry:
            histogram[carries] += ways
    expected_size = x - x // p if unit else x + 1
    assert sum(histogram) == expected_size
    return tuple(histogram)


def carry_count_with_incoming(n, p, incoming):
    count = 0
    while n:
        n, digit = divmod(n, p)
        incoming = int(2 * digit + incoming >= p)
        count += incoming
    return count


def count_carries_below(x, p, incoming, unit, threshold):
    if x < 0 or threshold <= 0:
        return 0
    digits, power = 1, p
    while power <= x:
        digits += 1
        power *= p
    if threshold > digits:
        return x - x // p if unit else x + 1
    return sum(incoming_carry_histogram_up_to(x, p, incoming, unit)[:threshold])


def exact_local_failure_count(width, height, p):
    assert 1 <= width <= height and p >= 2
    e0 = base.depth_cutoff(width, p)
    period = p ** e0
    small = 0
    for residue in range(width, period):
        quotient_bound = (height - residue) // period
        window_cost = (base.factorial_valuation(residue, p)
                       - base.factorial_valuation(residue - width, p))
        low_carries = base.central_valuation(residue, p)
        incoming = (2 * residue) // period
        assert incoming in (0, 1)
        small += count_carries_below(
            quotient_bound, p, incoming, False, window_cost - low_carries)

    high = 0
    exponent, power = e0, period
    while power <= height:
        for offset in range(width):
            quotient_bound = (height - offset) // power
            other_cost = (base.factorial_valuation(offset, p)
                          + base.factorial_valuation(width - 1 - offset, p))
            low_carries = base.central_valuation(offset, p)
            incoming = (2 * offset) // power
            assert incoming in (0, 1)
            high += count_carries_below(
                quotient_bound, p, incoming, True,
                exponent + other_cost - low_carries)
        exponent += 1
        power *= p
    total = small + high
    assert 0 <= total <= height - width + 1
    return {
        "prime": p,
        "cutoff_exponent": e0,
        "cutoff_prime_power": period,
        "failure_count_small_max_valuation": small,
        "failure_count_large_max_valuation": high,
        "exact_local_failure_count": total,
    }


def exact_local_union_bound(width, height):
    records = [exact_local_failure_count(width, height, p)
               for p in base.primes_below(width)]
    raw = sum(r["exact_local_failure_count"] for r in records)
    size = height - width + 1
    bound = min(size, raw)
    return {
        "width": width,
        "height": height,
        "interval_size": size,
        "small_prime_union_bound": bound,
        "uncapped_sum_of_exact_local_counts": raw,
        "relative_bound_decimal_diagnostic": format(bound / size, ".12g"),
        "local_records": records,
    }


def independent_small_audit():
    hist_cases = 0
    direct_carry_comparisons = 0
    for p in (2, 3, 5, 7, 11, 13, 17, 19):
        for x in (0, 1, 2, 3, 7, 19, 31, 64, 127, 257):
            for incoming in (0, 1):
                for unit in (False, True):
                    actual = Counter()
                    for q in range(x + 1):
                        if unit and q % p == 0:
                            continue
                        carries = carry_count_with_incoming(q, p, incoming)
                        corrected_legendre = (base.central_valuation(q, p)
                                              + incoming * base.valuation(2 * q + 1, p))
                        assert carries == corrected_legendre
                        actual[carries] += 1
                        direct_carry_comparisons += 1
                    predicted = incoming_carry_histogram_up_to(x, p, incoming, unit)
                    assert tuple(actual[k] for k in range(len(predicted))) == predicted
                    hist_cases += 1
    local_cases = 0
    checked_endpoints = 0
    for p in (2, 3, 5, 7, 11, 13, 17, 19):
        for width in (1, 2, 3, 5, 8, 12, 19):
            for height in sorted({width, width + 1, 31, 64, 127, 257, 1024, 4096}):
                if height < width:
                    continue
                actual = sum(
                    base.central_valuation(n, p)
                    < base.factorial_valuation(n, p) - base.factorial_valuation(n - width, p)
                    for n in range(width, height + 1)
                )
                predicted = exact_local_failure_count(width, height, p)
                assert actual == predicted["exact_local_failure_count"], \
                    (width, height, p, actual, predicted)
                local_cases += 1
                checked_endpoints += height - width + 1
    return {"bounded_histogram_cases": hist_cases,
            "direct_carry_and_corrected_Legendre_comparisons": direct_carry_comparisons,
            "exact_local_window_count_cases": local_cases,
            "direct_whole_window_Legendre_comparisons": checked_endpoints}


def main():
    small = independent_small_audit()
    records = [exact_local_union_bound(19, 10 ** exponent)
               for exponent in (12, 24, 48, 96)]
    script = Path(__file__)
    result = {
        "status": "ordinary_exact_integer_local_counts_audit_passed_not_Lean",
        "script_sha256": hashlib.sha256(script.read_bytes()).hexdigest(),
        "reused_basic_recurrence_script_sha256": hashlib.sha256(Path(base.__file__).read_bytes()).hexdigest(),
        "small_audit": small,
        "finite_height_certificates": records,
        "scope": "Each fixed-prime whole-window failure count is exact. The sum over primes is only a union bound. No governor-run or successful endpoint count is inferred.",
        "compiler_invoked": False,
        "catalog_closure_claimed": False,
        "endpoint_existence_claimed": False,
    }
    out = script.with_name("EXACT_SMALL_PRIME_WINDOW_COUNTS.json")
    out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"audit": small,
                      "height_bounds": [{k: r[k] for k in ("height", "small_prime_union_bound", "relative_bound_decimal_diagnostic")}
                                        for r in records],
                      "output_path": str(out),
                      "output_sha256": hashlib.sha256(out.read_bytes()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
