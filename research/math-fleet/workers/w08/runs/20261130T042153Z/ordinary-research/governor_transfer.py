"""Exact finite-height small-prime exception bounds for the governor-run bridge.

This computes carry-count distributions with digit DP, not an endpoint search.
The proof of the bridge and bound is in GOVERNOR_TRANSFER.md.  This is ordinary
integer verification and does not claim Lean certification or a full witness.
"""

from collections import defaultdict
from functools import lru_cache
from math import comb, factorial, isqrt
import hashlib
import json
from pathlib import Path


def primes_up_to(bound):
    return [p for p in range(2, bound + 1)
            if all(p % q for q in range(2, isqrt(p) + 1))]


def valuation(n, p):
    assert n > 0
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def factorial_valuation(n, p):
    total = 0
    while n:
        n //= p
        total += n
    return total


def binomial_valuation(n, p):
    return factorial_valuation(2 * n, p) - 2 * factorial_valuation(n, p)


@lru_cache(None)
def carry_histogram_up_to(x, p):
    """Histogram of v_p(C(2n,n)), for all 0 <= n <= x, by exact digit DP.

    Process digits from high to low, carrying a proposed outgoing carry and
    reconstructing the incoming one.  Final incoming carry must be zero.
    The tight state imposes n <= x, so no full-block approximation is used.
    """
    assert x >= 0 and p >= 2
    digits = []
    y = x
    while y:
        digits.append(y % p)
        y //= p
    if not digits:
        digits = [0]
    # Key: carry going to the already processed higher digit, tight, count.
    states = {(0, True, 0): 1, (1, True, 0): 1}
    for bound_digit in reversed(digits):
        nxt = defaultdict(int)
        for (outgoing, tight, carries), ways in states.items():
            limit = bound_digit if tight else p - 1
            for digit in range(limit + 1):
                for incoming in (0, 1):
                    if int(2 * digit + incoming >= p) != outgoing:
                        continue
                    key = (incoming,
                           tight and digit == bound_digit,
                           carries + outgoing)
                    nxt[key] += ways
        states = nxt
    hist = [0] * (len(digits) + 1)
    for (incoming, _tight, carries), ways in states.items():
        if incoming == 0:
            hist[carries] += ways
    assert sum(hist) == x + 1
    return tuple(hist)


def interval_histogram(low, high, p):
    assert 1 <= low <= high
    top = carry_histogram_up_to(high, p)
    bottom = carry_histogram_up_to(low - 1, p)
    return [top[i] - (bottom[i] if i < len(bottom) else 0)
            for i in range(len(top))]


def high_window_valuation_count(width, x, p, threshold):
    """Exact # width <= n <= x having some p^(threshold+1) | n-j."""
    assert 1 <= width <= x and threshold >= 0
    period = p ** (threshold + 1)
    size = x - width + 1
    if period <= width:
        return size
    blocks, tail = divmod(x + 1, period)
    result = width * blocks + min(width, tail) - width
    assert 0 <= result <= size
    return result


def exception_bound(width, x):
    """A certified union bound for governor runs failing full product payment."""
    assert 1 <= width <= x
    size = x - width + 1
    records = []
    total = 0
    for p in primes_up_to(width - 1):
        hist = interval_histogram(width, x, p)
        c = factorial_valuation(width - 1, p)
        candidates = []
        for t in range(len(hist) + 1):
            high = high_window_valuation_count(width, x, p, t)
            low = sum(hist[:min(len(hist), t + c)])
            candidates.append((high + low, t, high, low))
        bound, t, high, low = min(candidates)
        total += bound
        records.append({
            "prime": p, "factorial_cost": c, "threshold": t,
            "high_power_endpoints": high, "low_carry_endpoints": low,
            "union_bound": bound,
        })
    bound = min(size, total)
    return {
        "width": width, "height": x, "interval_size": size,
        "exception_bound": bound,
        "uncapped_sum": total,
        "relative_bound_decimal": format(bound / size, ".12g"),
        "local_records": records,
    }


def small_independent_audit():
    distribution_cases = 0
    integer_comparisons = 0
    for p in (2, 3, 5, 7, 11):
        for x in (0, 1, 2, 3, 5, 10, 31, 64, 100, 257):
            expected = [0] * len(carry_histogram_up_to(x, p))
            for n in range(x + 1):
                v = valuation(comb(2 * n, n), p)
                assert v == binomial_valuation(n, p)
                expected[v] += 1
                integer_comparisons += 1
            assert tuple(expected) == carry_histogram_up_to(x, p)
            distribution_cases += 1

    interval_cases = 0
    cost_cases = 0
    for width in (1, 2, 3, 5, 8, 12, 19):
        for x in (width, width + 1, 31, 64, 127, 257):
            if x < width:
                continue
            for p in primes_up_to(max(2, width - 1)):
                c = factorial_valuation(width - 1, p)
                for t in range(6):
                    expected = sum(
                        any((n - j) % p ** (t + 1) == 0 for j in range(width))
                        for n in range(width, x + 1)
                    )
                    assert expected == high_window_valuation_count(width, x, p, t)
                    interval_cases += 1
                for n in range(width, x + 1):
                    vals = [valuation(n - j, p) for j in range(width)]
                    assert sum(vals) <= max(vals) + c
                    cost_cases += 1

    # Full new implication, checked against direct integer binomial divisibility.
    bridge_cases = 0
    exceptional_endpoints = []
    governors = {n for n in range(1, 258) if comb(2 * n, n) % n == 0}
    for width in range(1, 13):
        g_not_w = []
        for n in range(width, 258):
            is_governor_run = all(n - j in governors for j in range(width))
            product = factorial(n) // factorial(n - width)
            is_window_witness = comb(2 * n, n) % product == 0
            if is_governor_run and not is_window_witness:
                g_not_w.append(n)
            if is_governor_run:
                for p in primes_up_to(n):
                    if p >= width:
                        assert valuation(product, p) <= binomial_valuation(n, p)
            bridge_cases += 1
        assert len(g_not_w) <= exception_bound(width, 257)["exception_bound"]
        if g_not_w:
            exceptional_endpoints.append({"width": width, "endpoints": g_not_w})

    return {
        "distribution_cases": distribution_cases,
        "direct_binomial_comparisons": integer_comparisons,
        "high_power_interval_cases": interval_cases,
        "window_cost_cases": cost_cases,
        "full_bridge_direct_cases": bridge_cases,
        "governor_runs_failing_product": exceptional_endpoints,
        "scope": "Finite checks of new counting/transfer statements, not an endpoint search.",
    }


def main():
    audit = small_independent_audit()
    records = [exception_bound(width, 10 ** exponent)
               for width in (3, 6, 19)
               for exponent in (12, 24, 48, 96)]
    path = Path(__file__)
    out = {
        "status": "ordinary_math_finite_integer_audit_passed",
        "lean_compiled": False,
        "script_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "small_audit": audit,
        "height_certificates": records,
        "meaning": (
            "At least governor_run_count(width,height)-exception_bound endpoints "
            "satisfy full window divisibility. No lower bound for governor runs "
            "is assumed or proved by this computation."
        ),
    }
    target = path.with_name("finite_height_audit.json")
    target.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps({
        "audit": audit,
        "bounds": [
            {key: r[key] for key in ("width", "height", "exception_bound", "relative_bound_decimal")}
            for r in records
        ],
        "output": str(target),
    }, indent=2))


if __name__ == "__main__":
    main()
