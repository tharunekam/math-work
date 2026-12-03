#!/usr/bin/env python3
"""Reconcile the same-repository w10 obstruction with the pre-existing w03 model.

This is an independent exact cross-check of a new obstruction, not a proof of
the original sign conjecture and not a rerun of an accepted Lean certificate.
"""
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

from explore_groups import partitions_exact, cycle_contribution


def rational(value):
    return {"numerator": value.numerator, "denominator": value.denominator}


def main():
    root = Path(__file__).resolve().parent
    reference_path = root / "w10-counterexample-106-input.json"
    reference = json.loads(reference_path.read_text())
    total = Fraction()
    all_even = Fraction()
    positive = Fraction()
    negative = Fraction()
    count = negative_count = lower = upper = even_count = 0
    scale = 10**9
    for parts in partitions_exact(106, 4):
        term = cycle_contribution(parts)
        total += term
        count += 1
        lower += scale * term.numerator // term.denominator
        upper += -((-scale * term.numerator) // term.denominator)
        if term < 0:
            negative += term
            negative_count += 1
        else:
            positive += term
        if all(a % 2 == 0 for a in parts):
            all_even += term
            even_count += 1
    half = sum((cycle_contribution(p) for p in partitions_exact(53, 4)), Fraction())
    expected = Fraction(**reference["exact_E4"])
    assert total == expected < 0
    assert count == reference["partition_count"] == 8505
    assert negative_count == 2288
    assert lower == reference["sum_floor_scaled"] == -2200776
    assert upper == reference["sum_ceil_scaled"] == -2192271 < 0
    assert even_count == reference["all_even_partition_count"] == 1089
    assert all_even == Fraction(**reference["all_even_contribution"])
    assert half == Fraction(**reference["E4_at_53"])
    assert all_even == Fraction(-5, 16) * half
    assert positive + negative == total
    result = {
        "repository": "tharunekam/open-math-agents",
        "reviewer": "/root",
        "source_commit": "4b975a949271ed3f354c75fb25891e224b587d54",
        "source_path": "research/math-fleet/workers/w10/runs/20261130T040152Z/fourth-order-counterexample/COUNTEREXAMPLE_106.json",
        "source_input_sha256": sha256(reference_path.read_bytes()).hexdigest(),
        "review_scope": "New complete fourth-order obstruction, using the pre-existing w03 enumeration and moment implementation",
        "verdict": "exact_match_negative_complete_group",
        "n": 106,
        "partition_count": count,
        "negative_partition_count": negative_count,
        "exact_fourth_order_component": rational(total),
        "scale": scale,
        "floor_sum": lower,
        "ceiling_sum": upper,
        "all_even_partition_count": even_count,
        "all_even_contribution": rational(all_even),
        "half_degree_component": rational(half),
        "dilation_identity_exact": True,
        "positive_subtotal": rational(positive),
        "negative_subtotal": rational(negative),
        "full_sign_conjecture_refuted": False,
        "full_fourth_order_positivity_refuted": True,
        "kernel_checked": False,
        "novelty_claimed": False,
        "implementation_sha256": sha256((root / "explore_groups.py").read_bytes()).hexdigest(),
        "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    out = root / "independent_review" / "COMPLETE_FOURTH_106_REVIEW.json"
    out.parent.mkdir(exist_ok=True)
    out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: result[k] for k in ["verdict", "partition_count", "negative_partition_count", "floor_sum", "ceiling_sum", "dilation_identity_exact"]}))


if __name__ == "__main__":
    main()
