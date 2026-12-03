#!/usr/bin/env python3
"""Small exact certificates for FIXED_EXCESS_DIAGONALS.md.

The universal statements are proved in the report, not inferred from these
checks. This script uses only the Python standard library and the frozen
arithmetic helpers in this directory. It performs no network or repository
writes and does not claim Lean verification or full catalog nonnegativity.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from math import factorial, prod
from pathlib import Path
import json

from explore_groups import factor, partitions, partitions_exact, cycle_contribution
from certificates import excess_coefficients, normalized_finite_data, finite_moment


FROZEN_HASHES = {
    "LOG_MOMENT_REDUCTION.md":
        "6fbc2791fe7355a791dbd7a049ad5f3facd587e774e6f16c4ae7950a03b0e17f",
    "explore_groups.py":
        "7aae303d95d216cb859ccdfd8d059f53ac0bc97a5cababbda1dc6d5963d13e15",
    "certificates.py":
        "61089525de5d9af9f15d65cd1927253ab4522a0e42939999f34ce66faeac5433",
}


def check_frozen_sources():
    base = Path(__file__).parent
    for name, expected in FROZEN_HASHES.items():
        actual = sha256((base / name).read_bytes()).hexdigest()
        assert actual == expected, (name, actual, expected)


def explicit_excess_coefficients(delta):
    """Compute (12) directly, separately from the general-valuation helper."""
    sums = defaultdict(Fraction)
    rows = []
    for excess in partitions(delta):
        nonones = tuple(a + 1 for a in excess)
        s = len(nonones)
        multiplicities = Counter(excess)
        prime_counts = Counter()
        for k in nonones:
            prime_counts.update(p for p, _ in factor(k))
        local = {
            p: Fraction(p + (-1)**nu * (p - 1)**nu, p + 1)
            for p, nu in prime_counts.items()
        }
        moment_value = prod(local.values(), start=Fraction(1))
        multiplicity_factor = prod(factorial(m) for m in multiplicities.values())
        denominator = prod(nonones) * multiplicity_factor
        value = moment_value / denominator
        pattern_bound = Fraction(1, multiplicity_factor)
        assert abs(value) <= pattern_bound <= 1, (excess, value, pattern_bound)
        for p, nu in prime_counts.items():
            assert abs(local[p]) <= (p - 1)**nu
        sums[s] += value
        rows.append({
            "excess_parts": excess,
            "nonone_parts": nonones,
            "s": s,
            "moment": str(moment_value),
            "weight": str(value),
            "absolute_weight_bound": str(pattern_bound),
        })
    return dict(sums), rows


def coefficients_top(delta):
    return Fraction(1, (3 if delta % 2 else 1) * 2**delta * factorial(delta))


def first_even_above(delta):
    return delta + (2 if delta % 2 == 0 else 1)


def sum_diagonal(coefficients, r):
    return sum((b / factorial(r - s) for s, b in coefficients.items()), Fraction(0))


def verify_diagonals(bound=12):
    checks = []
    pattern_count = 0
    divisor_checks = 0
    divisor_products = 0
    full_partition_comparisons = 0
    for delta in range(1, bound + 1):
        coefficients, rows = explicit_excess_coefficients(delta)
        general, _ = excess_coefficients(delta)
        assert coefficients == general, (delta, coefficients, general)
        pattern_count += len(rows)
        b = coefficients_top(delta)
        assert coefficients[delta] == b
        cminus = sum((max(Fraction(0), -v) for s, v in coefficients.items()
                      if s < delta), Fraction(0))
        cabs = sum((abs(v) for s, v in coefficients.items() if s < delta), Fraction(0))
        partition_number = len(rows)
        assert cminus <= cabs <= partition_number - 1
        K = 3 * 2**delta * factorial(delta) * partition_number
        coarse_first_even = delta + K + (delta + K) % 2
        assert coarse_first_even > delta
        assert coarse_first_even % 2 == 0
        assert Fraction(coarse_first_even - delta + 1) > cminus / b

        sample_rows = []
        for r in [first_even_above(delta), first_even_above(delta) + 2]:
            n = r + delta
            closed = sum_diagonal(coefficients, r)
            actual = sum((cycle_contribution(parts)
                          for parts in partitions_exact(n, r)), Fraction(0))
            full_partition_comparisons += 1
            assert actual == closed, (delta, r, actual, closed)
            normalized = closed * factorial(r - delta)
            bound_denominator = r - delta + 1
            error_bound = cabs / bound_denominator
            lower_bound = b - cminus / bound_denominator
            assert abs(normalized - b) <= error_bound
            assert normalized >= lower_bound
            sample_rows.append({
                "r": r, "n": n, "Q": str(closed),
                "normalized_Q": str(normalized),
                "normalized_lower_bound": str(lower_bound),
                "absolute_error": str(abs(normalized - b)),
                "absolute_error_bound": str(error_bound),
            })

        # Compare the local formula directly with the finite catalog-weighted
        # Ramanujan sum for a deliberately small subset. This avoids relying
        # only on two implementations of the same local product.
        finite_rows = []
        if delta <= 6:
            r = first_even_above(delta)
            ds, S, ram, _ = normalized_finite_data(r + delta)
            for row in rows:
                parts = tuple(row["nonone_parts"]) + (1,) * (r - row["s"])
                expected = Fraction(row["moment"])
                actual = finite_moment(parts, ds, S, ram)
                assert actual == expected, (delta, r, parts, actual, expected)
                divisor_checks += 1
                divisor_products += len(ds)
                finite_rows.append({"nonone_parts": row["nonone_parts"],
                                    "moment": str(actual)})
        checks.append({
            "delta": delta,
            "partition_number": partition_number,
            "B": {str(s): str(v) for s, v in sorted(coefficients.items())},
            "top": str(b), "C_minus": str(cminus), "C_abs": str(cabs),
            "C_minus_over_top": str(cminus / b),
            "coarse_first_even_r": coarse_first_even,
            "sample_diagonal_checks": sample_rows,
            "finite_divisor_moment_checks": finite_rows,
            "pattern_absolute_bound_checks": len(rows),
        })
    return {
        "excess_range": [1, bound],
        "pattern_checks": pattern_count,
        "full_partition_formula_comparisons": full_partition_comparisons,
        "finite_divisor_moment_comparisons": divisor_checks,
        "individual_finite_divisor_products": divisor_products,
        "rows": checks,
    }


def verify_excess_seven():
    coefficients, _ = explicit_excess_coefficients(7)
    expected = {
        1: Fraction(1, 24), 2: Fraction(577, 15120),
        3: Fraction(67, 4320), 4: Fraction(-29, 155520),
        5: Fraction(37, 41472), 6: Fraction(1, 138240),
        7: Fraction(1, 1935360),
    }
    assert coefficients == expected
    cminus = Fraction(29, 155520)
    b = coefficients[7]
    assert cminus / b == Fraction(3248, 9)
    first_even_from_ratio = 368
    assert Fraction(first_even_from_ratio - 7 + 1) > cminus / b
    assert Fraction(first_even_from_ratio - 2 - 7 + 1) <= cminus / b
    normalized_at_threshold = sum((v * Fraction(factorial(361), factorial(368 - s))
                                   for s, v in coefficients.items()), Fraction(0))
    lower_at_threshold = b - cminus / 362
    assert normalized_at_threshold >= lower_at_threshold > 0
    K = 3 * 2**7 * factorial(7) * 15
    coarse_first_even = 7 + K + 1
    assert K == 29030400 and coarse_first_even == 29030408
    return {
        "B": {str(s): str(v) for s, v in sorted(coefficients.items())},
        "C_minus": str(cminus), "top": str(b),
        "C_minus_over_top": str(cminus / b),
        "sufficient_first_even_r_from_ratio": first_even_from_ratio,
        "normalized_lower_bound_at_r_368": str(lower_at_threshold),
        "normalized_Q_at_r_368": str(normalized_at_threshold),
        "coarse_first_even_r": coarse_first_even,
        "threshold_claim": "Sufficient bounds only; no claim of optimality or failure below them.",
    }


def verify_zero_excess():
    rows = []
    for r in [2, 4, 6, 8, 10, 12]:
        actual = cycle_contribution((1,) * r)
        assert actual == Fraction(1, factorial(r))
        rows.append({"r": r, "Q": str(actual)})
    return rows


def main():
    check_frozen_sources()
    report = {
        "status": "PASS",
        "scope": (
            "Small arithmetic certificates for a universal ordinary-mathematical "
            "fixed-excess theorem. No all-component positivity, full catalog "
            "nonnegativity, novelty, or Lean verification claim."
        ),
        "frozen_source_sha256": FROZEN_HASHES,
        "zero_excess": verify_zero_excess(),
        "fixed_excess_diagonals": verify_diagonals(),
        "signed_excess_seven_example": verify_excess_seven(),
    }
    path = Path(__file__).with_name("fixed_excess_certificates.json")
    path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    counts = report["fixed_excess_diagonals"]
    print(json.dumps({
        "status": "PASS", "path": str(path),
        "excess_partition_checks": counts["pattern_checks"],
        "full_partition_formula_comparisons": counts["full_partition_formula_comparisons"],
        "finite_divisor_moment_comparisons": counts["finite_divisor_moment_comparisons"],
        "individual_finite_divisor_products": counts["individual_finite_divisor_products"],
    }, sort_keys=True))


if __name__ == "__main__":
    main()
