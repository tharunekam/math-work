"""Independent finite checks of the reviewed GovernorTransfer statements.

Uses integer factorial valuations and exact central-binomial recurrence, not
the author's audit code. Finite checks are corroboration, not a Lean verdict.
"""
from pathlib import Path
import hashlib
import json
import math

ROOT = Path(__file__).resolve().parent
SOURCE_SHA256 = "d1dd002eedd9e290c5a2aa94cf08695eae4cc5822eb73c5dc2a4a29fae41fd16"


def factorial_valuation(n, p):
    answer = 0
    while n:
        n //= p
        answer += n
    return answer


def central_valuation(n, p):
    return factorial_valuation(2 * n, p) - 2 * factorial_valuation(n, p)


def factor(n):
    answer = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            answer[p] = answer.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        answer[n] = answer.get(n, 0) + 1
    return answer


def valuation(n, p):
    assert n > 0
    answer = 0
    while n % p == 0:
        n //= p
        answer += 1
    return answer


def run():
    source = (ROOT / "GovernorTransfer.lean").read_bytes()
    assert hashlib.sha256(source).hexdigest() == SOURCE_SHA256
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    shift_count = 0
    for p in primes:
        for q in range(201):
            m = p * q
            for j in range(p):
                assert central_valuation(m, p) <= central_valuation(m + j, p)
                shift_count += 1

    residue_divisor_count = 0
    residue_window_count = 0
    for p in range(1, 18):
        for n in range(201):
            for length in range(min(n, p) + 1):
                divisors = [j for j in range(length) if (n - j) % p == 0]
                assert len(divisors) <= 1
                for j in divisors:
                    assert n % p == j
                    residue_divisor_count += 1
                residue_window_count += 1

    binomial = 1
    governor_run = 0
    governor_count = 0
    nonempty_windows = 0
    large_prime_checks = 0
    small_paid_windows = 0
    small_unpaid_windows = []
    nontrivial_runs = []
    # Exact empty-window test, including n = L = 0.
    empty_window_count = 5001
    assert 1 % math.prod([]) == 0
    for n in range(1, 5001):
        binomial = binomial * 2 * (2 * n - 1) // n
        assert binomial > 0
        is_governor = binomial % n == 0
        governor_run = governor_run + 1 if is_governor else 0
        governor_count += is_governor
        if governor_run >= 2:
            nontrivial_runs.append([n, governor_run])
        # Empty descending factorial is 1, so its divisibility holds at every n.
        assert binomial % math.prod([]) == 0
        for length in range(1, governor_run + 1):
            assert length <= n
            nonempty_windows += 1
            divisor = math.prod(range(n - length + 1, n + 1))
            exponents = {}
            for j in range(length):
                for p, e in factor(n - j).items():
                    exponents[p] = exponents.get(p, 0) + e
            assert divisor == math.prod(p ** e for p, e in exponents.items())
            for p, exponent in exponents.items():
                # Direct binomial arithmetic independently agrees with Legendre.
                assert valuation(binomial, p) == central_valuation(n, p)
                if p >= length:
                    assert exponent <= valuation(binomial, p)
                    large_prime_checks += 1
            small_paid = all(
                exponent <= central_valuation(n, p)
                for p, exponent in exponents.items() if p < length
            )
            if small_paid:
                assert binomial % divisor == 0
                small_paid_windows += 1
            else:
                small_unpaid_windows.append([n, length])

    excluded_hypotheses = [
        {"omitted": "p divides m", "p": 2, "m": 3, "j": 1,
         "before": central_valuation(3, 2), "after": central_valuation(4, 2)},
        {"omitted": "j < p", "p": 3, "m": 6, "j": 3,
         "before": central_valuation(6, 3), "after": central_valuation(9, 3)},
    ]
    assert all(case["before"] > case["after"] for case in excluded_hypotheses)
    result = {
        "source_sha256": SOURCE_SHA256,
        "status": "all_finite_assertions_passed",
        "compiled": False,
        "arithmetic": "Exact Python integers; central binomial recurrence plus independent Legendre valuations.",
        "shift": {"primes": primes, "quotient_range": [0, 200],
                  "all_shifts_j_below_p": True, "checks": shift_count},
        "residue_uniqueness": {"modulus_range": [1, 17], "endpoint_range": [0, 200],
                               "all_lengths_le_min_n_p": True,
                               "windows": residue_window_count,
                               "divisible_term_checks": residue_divisor_count},
        "governor_windows": {"endpoint_range": [0, 5000], "governor_count": governor_count,
                             "empty_windows": empty_window_count,
                             "nonempty_windows": nonempty_windows,
                             "relevant_large_prime_checks": large_prime_checks,
                             "small_prime_hypothesis_satisfied_windows": small_paid_windows,
                             "small_prime_hypothesis_unsatisfied_windows": small_unpaid_windows,
                             "runs_at_least_two": nontrivial_runs},
        "strict_hypothesis_counterexamples": excluded_hypotheses,
        "scope": "Finite corroboration only; the universally quantified proof is reviewed separately and awaits Lean.",
    }
    output = ROOT / "GOVERNOR_TRANSFER_FINITE_REVIEW.json"
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    run()
