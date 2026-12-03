#!/usr/bin/env python3
"""Only degree-nine first-row arithmetic and one mixed logarithmic moment."""
import hashlib
import itertools
import json
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
INPUTS = {
    "../first-row-prime-recurrence/FIRST_ROW_PRIME_RECURRENCE.md":
        "f7ec99b62fb8808b484740313466a2d371098e933f5ff4aaac963e57d5af1bed",
    "../complete-mean-operator/FULL_POWER_HALF_KERNEL_AND_CONE_OBSTRUCTIONS.md":
        "312ee420cd7d764c90e5c802d8c48b5c3a90d5d17e41ccb43a1ebdf370f9510e",
    "../entrywise-quarter-obstruction/ENTRYWISE_QUARTER_OBSTRUCTION.md":
        "e074dc255a2356eb92e1946b24fd0450afb7a12ac52020f477b487cfee96cff5",
}
N = 9
PRIMES = (3, 5, 7)


def zero():
    return [Q(0) for _ in range(N + 1)]


def add(a, b):
    return [u + v for u, v in zip(a, b)]


def scale(a, t):
    return [u * t for u in a]


def mul(a, b):
    return [sum((a[k] * b[n-k] for k in range(n+1)), Q(0))
            for n in range(N+1)]


def power(a, r):
    out = [Q(1)] + [Q(0)] * N
    for _ in range(r):
        out = mul(out, a)
    return out


def exp_series(a):
    assert a[0] == 0
    out = [Q(1)] + [Q(0)] * N
    for n in range(1, N+1):
        out[n] = sum((k * a[k] * out[n-k] for k in range(1, n+1)), Q(0)) / n
    return out


def twice_sinh_half(a):
    return add(exp_series(scale(a, Q(1, 2))), scale(exp_series(scale(a, Q(-1, 2))), -1))


def rho(k):
    out = Q(1)
    for p in PRIMES:
        if k % p == 0:
            out /= p+1
    return out


def state_weight(bits, primes=PRIMES):
    out = Q(1)
    for p, bit in zip(primes, bits):
        out *= Q(1 if bit else p, p+1)
    return out


def log_series(bits):
    out = zero()
    for k in range(1, N+1):
        value = 1
        for p, bit in zip(PRIMES, bits):
            if k % p == 0:
                value *= 1-p*bit
        out[k] = Q(value, k)
    return out


def main():
    input_rows = []
    for relative, expected in INPUTS.items():
        raw = (HERE / relative).read_bytes()
        actual = hashlib.sha256(raw).hexdigest()
        assert actual == expected, (relative, actual)
        input_rows.append({"path": relative, "sha256": actual, "bytes": len(raw)})

    states = list(itertools.product((0, 1), repeat=3))
    assert sum((state_weight(b) for b in states), Q(0)) == 1
    ell = [Q(0)] + [rho(k)/k for k in range(1, N+1)]
    average_log = zero()
    average_a = zero()
    variance = zero()
    centered_third = zero()
    raw_moments = {r: zero() for r in (3, 5, 7, 9)}
    for bits in states:
        weight = state_weight(bits)
        L = log_series(bits)
        Z = add(L, scale(ell, -1))
        average_log = add(average_log, scale(L, weight))
        average_a = add(average_a, scale(twice_sinh_half(L), weight))
        variance = add(variance, scale(power(Z, 2), weight))
        centered_third = add(centered_third, scale(power(Z, 3), weight))
        for r in raw_moments:
            raw_moments[r] = add(raw_moments[r], scale(power(L, r), weight))

        reconstructed = zero()
        for subset in itertools.product((0, 1), repeat=3):
            e = 1
            W_e = Q(1)
            for p, chosen, bit in zip(PRIMES, subset, bits):
                if chosen:
                    e *= p
                    W_e *= p-p*(p+1)*bit
            F_e = [Q(0)] + [rho(k)/k if k % e == 0 else Q(0)
                              for k in range(1, N+1)]
            reconstructed = add(reconstructed, scale(F_e, W_e))
        assert reconstructed == L
    assert average_log == ell

    diagonal_variance = zero()
    for subset in itertools.product((0, 1), repeat=3):
        e = 1
        for p, chosen in zip(PRIMES, subset):
            if chosen:
                e *= p
        if e == 1:
            continue
        F_e = [Q(0)] + [rho(k)/k if k % e == 0 else Q(0)
                         for k in range(1, N+1)]
        diagonal_variance = add(diagonal_variance, scale(mul(F_e, F_e), e**3))
    assert variance == diagonal_variance
    assert all(v >= 0 for v in variance)
    assert {k: v for k, v in enumerate(variance) if v} == {6: Q(3, 16), 9: Q(3, 16)}
    assert {k: v for k, v in enumerate(centered_third) if v} == {9: Q(-3, 32)}

    mean_reference = twice_sinh_half(ell)
    sinh_half_mean = scale(mean_reference, Q(1, 2))
    variance_reservoir = scale(mul(sinh_half_mean, variance), Q(1, 4))
    reservoir = add(mean_reference, variance_reservoir)
    # Up to degree nine only the constant of cosh(ell/2) times M3/24 remains.
    remainder = scale(centered_third, Q(1, 24))
    assert average_a == add(reservoir, remainder)
    assert average_a[9] == Q(4753, 98304) > 0
    assert mean_reference[9] == Q(4849, 98304)
    assert reservoir[9] == Q(5137, 98304)
    assert variance_reservoir[9] == Q(3, 1024)
    assert remainder[9] == Q(-1, 256)
    assert average_a[9] - mean_reference[9] == Q(-1, 1024)
    diffs = {r: raw_moments[r][9] - power(ell, r)[9] for r in raw_moments}
    assert diffs == {3: Q(-3, 64), 5: Q(15, 8), 7: Q(0), 9: Q(0)}
    assert raw_moments[3][9] == Q(641, 1512)
    assert diffs[3]/24 + diffs[5]/1920 == Q(-1, 1024)

    # A single index, not a degree-range search: primes not dividing 15 average out.
    mixed_mean = Q(0)
    mixed_second = Q(0)
    for bits in itertools.product((0, 1), repeat=2):
        weight = state_weight(bits, (3, 5))
        value = (1-3*bits[0]) * (1-5*bits[1])
        mixed_mean += weight*value
        mixed_second += weight*value**2
    mixed_variance = mixed_second - mixed_mean**2
    assert mixed_mean == Q(1, 24)
    assert mixed_second == Q(49, 8)
    assert mixed_variance == Q(3527, 576)
    assert mixed_variance == Q(3**3+5**3+15**3, 24**2)
    assert Q(15**3, 24**2) == Q(375, 64)

    result = {
        "status": "PASS_BOUNDED_EXACT_ARITHMETIC",
        "scope": {
            "actual_first_row_degree": 9,
            "odd_prime_states": 8,
            "odd_primes": list(PRIMES),
            "mixed_logarithmic_index": 15,
            "mixed_scalar_states": 4,
            "other_actual_primes_at_15": "Average out because they do not divide 15",
            "range_scan": False,
            "general_first_row_positivity_proved": False,
            "full_coefficient_sign_claim": False,
            "native_lean_check": False,
        },
        "input_bindings": input_rows,
        "degree_nine": {
            "a9": str(average_a[9]),
            "mean_log_sinh_reference": str(mean_reference[9]),
            "actual_minus_reference": str(average_a[9]-mean_reference[9]),
            "mean_log_coefficient": str(ell[9]),
            "variance_coefficients": {str(k): str(v) for k, v in enumerate(variance) if v},
            "centered_third": str(centered_third[9]),
            "positive_variance_contribution": str(variance_reservoir[9]),
            "positive_reservoir": str(reservoir[9]),
            "remaining_centered_contribution": str(remainder[9]),
            "raw_cubic_coefficient": str(raw_moments[3][9]),
            "raw_odd_moment_minus_mean_power": {str(r): str(v) for r, v in diffs.items()},
            "full_prime_two_multiplier": "1",
        },
        "mixed_index_15": {
            "mean_Y15": str(mixed_mean),
            "second_Y15": str(mixed_second),
            "variance_Y15": str(mixed_variance),
            "e15_contribution_to_variance_Y15": str(Q(15**3, 24**2)),
        },
        "verified_identities": [
            "Statewise orthogonal centered-prime expansion through degree 9",
            "Exact mean-log coefficients with all primes through 9",
            "Positive variance diagonalization through degree 9",
            "Exact centered reconstruction through degree 9",
            "Cubic/fifth cancellation producing -1/1024 at degree 9",
            "Positive actual odd and full first-row entry at degree 9",
            "Mixed-prime variance term retained at logarithmic index 15",
        ],
    }
    destination = HERE / "FIRST_ROW_CENTERED_RESULT.json"
    destination.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "status": result["status"],
        "output": str(destination),
        "sha256": hashlib.sha256(destination.read_bytes()).hexdigest(),
        "a9": str(average_a[9]),
        "mean_log_comparison_defect": str(average_a[9]-mean_reference[9]),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
