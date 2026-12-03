#!/usr/bin/env python3
"""Eight exact moments for the universal four-cycle redistribution obstruction."""
from collections import Counter
from fractions import Fraction
from math import factorial, prod
from pathlib import Path
import json

from certificates import normalized_finite_data, finite_moment
from explore_groups import moment, cycle_contribution
from fixed_excess_certificates import check_frozen_sources, FROZEN_HASHES


def main():
    check_frozen_sources()
    result_rows = []
    comparisons = 0
    divisor_products = 0
    for p, expected_group in [(3, Fraction(53, 12960)), (5, Fraction(-7687, 756000))]:
        n = 3 * p + 1
        ds, S, ram, _ = normalized_finite_data(n)
        rows = []
        total = Fraction(0)
        positive_total = Fraction(0)
        for a in range(1, p + 1):
            parts = tuple(sorted((1, p, a, 2 * p - a)))
            direct_moment = finite_moment(parts, ds, S, ram)
            assert direct_moment == moment(parts)
            comparisons += 1
            divisor_products += len(ds)
            counts = Counter(parts)
            z = prod(k**m * factorial(m) for k, m in counts.items())
            value = direct_moment / z
            assert value == cycle_contribution(parts)
            if a < p:
                assert 0 < direct_moment <= Fraction(1, p + 1)
                positive_total += value
            else:
                assert value == -Fraction((p - 1)**3 - p, 6 * p**3 * (p + 1))
            total += value
            rows.append({"a": a, "parts": parts, "moment": str(direct_moment),
                         "cycle_denominator": z, "cycle_contribution": str(value)})
        harmonic = sum((Fraction(1, j) for j in range(1, 2 * p)), Fraction(0))
        positive_bound = Fraction(p * harmonic - 1, 2 * p**3 * (p + 1))
        assert positive_total <= positive_bound
        harmonic_group_bound = positive_bound - Fraction((p - 1)**3 - p, 6 * p**3 * (p + 1))
        assert total <= harmonic_group_bound
        assert total == expected_group
        polynomial_bound = None
        if p >= 5:
            assert harmonic <= p - 1
            polynomial_bound = -Fraction(p * (p - 1) * (p - 5) + 2, 6 * p**3 * (p + 1))
            assert harmonic_group_bound <= polynomial_bound < 0
        result_rows.append({
            "p": p, "n": n, "partitions": rows, "positive_total": str(positive_total),
            "positive_upper_bound": str(positive_bound), "harmonic_number": str(harmonic),
            "group_total": str(total), "harmonic_group_upper_bound": str(harmonic_group_bound),
            "polynomial_group_upper_bound": str(polynomial_bound) if polynomial_bound is not None else None,
        })
    assert result_rows[1]["positive_total"] == "89/30240"
    assert result_rows[1]["polynomial_group_upper_bound"] == "-1/2250"
    report = {
        "status": "PASS",
        "scope": "Eight finite normalization checks supporting a universal negative-subgroup proof; no counterexample to Q4 or full catalog nonnegativity.",
        "frozen_source_sha256": FROZEN_HASHES,
        "finite_divisor_moment_comparisons": comparisons,
        "individual_divisor_products": divisor_products,
        "rows": result_rows,
    }
    path = Path(__file__).with_name("four_cycle_obstruction_certificate.json")
    path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": "PASS", "path": str(path),
                      "finite_divisor_moment_comparisons": comparisons,
                      "individual_divisor_products": divisor_products}, sort_keys=True))


if __name__ == "__main__":
    main()
