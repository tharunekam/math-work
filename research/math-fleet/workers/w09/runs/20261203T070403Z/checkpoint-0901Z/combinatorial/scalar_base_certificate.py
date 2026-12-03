"""Exact finite part of an all-n scalar convex-order proof.

The accompanying scalar-base-proof.md supplies the analytic argument for
n >= 13. This script verifies the remaining n=4,...,12 at the three necessary
call-function breakpoints, and records exact fractions. It does not claim to
verify the full multivariate MO conjecture or provide a Lean receipt.
"""

from fractions import Fraction
from math import comb
from pathlib import Path
import json


def fraction_json(x):
    return {"numerator": x.numerator, "denominator": x.denominator}


def call_values(n, threshold):
    r = 2 * n - 2
    lhs = sum(Fraction(comb(r, k) * (n - 1) ** (r - k), n**r)
              * max(n * k - threshold, 0) for k in range(r + 1))
    rhs = sum(Fraction(comb(n - 1, z), 2**n)
              * (max(2 * z - threshold, 0)
                 + max(2 * z + r - threshold, 0)) for z in range(n))
    return lhs, rhs


def main():
    cases = []
    for n in range(4, 13):
        p = Fraction(n - 1, n) ** (2 * n - 2)
        formulas = [n - 2 + n * p,
                    4 * n * p - 2,
                    (9 * n - Fraction(n, n - 1)) * p - n - 2]
        for multiple, formula in enumerate(formulas, start=1):
            lhs, rhs = call_values(n, multiple * n)
            assert lhs == formula
            assert lhs >= rhs
            cases.append({"n": n, "threshold": multiple * n,
                          "left_call": fraction_json(lhs),
                          "right_call": fraction_json(rhs),
                          "gap": fraction_json(lhs - rhs)})

    # These endpoint rational calculations certify the n >= 13 estimates in
    # the proof, after bounding the increasing affine terms at n=13.
    large_n_margins = {
        "threshold_n": 13 * (Fraction(324, 2401) - Fraction(1, 16)) - Fraction(1, 2),
        "threshold_2n": 13 * Fraction(191, 4802) - Fraction(1, 2) - Fraction(1, 4096),
        "threshold_3n": 13 * (Fraction(515, 2401) - Fraction(1, 32)) - 2 - Fraction(648, 2401),
    }
    assert all(x > 0 for x in large_n_margins.values())
    n3_lhs, n3_rhs = call_values(3, 3)
    assert n3_lhs == Fraction(43, 27) and n3_rhs == Fraction(13, 8)
    result = {
        "status": "exact finite arithmetic verified; not a Lean checker receipt",
        "claim": "scalar convex-order base for n>=4; all-n proof in scalar-base-proof.md",
        "finite_n_range": [4, 12],
        "finite_case_count": len(cases),
        "finite_cases": cases,
        "large_n_lower_margins_at_13": {k: fraction_json(v) for k, v in large_n_margins.items()},
        "n3_obstruction": {"threshold": 3, "gap": fraction_json(n3_lhs - n3_rhs)},
    }
    output = Path(__file__).with_name("scalar-base-receipt.json")
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"output": str(output), "finite_case_count": len(cases),
                      "minimum_finite_gap": fraction_json(min(
                          Fraction(case["gap"]["numerator"], case["gap"]["denominator"])
                          for case in cases)),
                      "large_n_margins": result["large_n_lower_margins_at_13"]}, indent=2))


if __name__ == "__main__":
    main()
