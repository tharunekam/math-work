#!/usr/bin/env python3
"""Exact finite identities supporting the universal excess-seven corollary."""
from fractions import Fraction
from hashlib import sha256
from math import factorial, gcd
from pathlib import Path
import json

from explore_groups import partitions_exact, cycle_contribution
from fixed_excess_certificates import explicit_excess_coefficients, check_frozen_sources


def main():
    check_frozen_sources()
    base = Path(__file__).parent
    fixed_report_sha = "e10a4f2b2d88488177c1d18ca89c7f683f7279f8fd847a294f989aa8c5330d9e"
    assert sha256((base / "FIXED_EXCESS_DIAGONALS.md").read_bytes()).hexdigest() == fixed_report_sha
    B, rows = explicit_excess_coefficients(7)
    expected = {
        (8,): Fraction(1, 24),
        (2, 7): Fraction(1, 336),
        (3, 6): Fraction(7, 216),
        (4, 5): Fraction(1, 360),
        (2, 2, 6): Fraction(1, 576),
        (2, 3, 5): Fraction(1, 2160),
        (2, 4, 4): Fraction(1, 192),
        (3, 3, 4): Fraction(7, 864),
        (2, 2, 2, 5): Fraction(1, 4320),
        (2, 2, 3, 4): Fraction(1, 1152),
        (2, 3, 3, 3): Fraction(-5, 3888),
        (2, 2, 2, 2, 4): Fraction(1, 4608),
        (2, 2, 2, 3, 3): Fraction(7, 10368),
        (2, 2, 2, 2, 2, 3): Fraction(1, 138240),
        (2, 2, 2, 2, 2, 2, 2): Fraction(1, 1935360),
    }
    assert {tuple(row["nonone_parts"]): Fraction(row["weight"]) for row in rows} == expected
    assert all(v > 0 for s, v in B.items() if s != 4)
    assert B[4] == Fraction(-29, 155520)
    assert B[3] + B[4] == Fraction(2383, 155520) > 0
    assert 2 * B[5] + B[4] == Fraction(497, 311040) > 0
    exceptions = []
    for r, expected_q in [(4, Fraction(45013, 1088640)), (6, Fraction(9281, 1741824))]:
        parts_list = list(partitions_exact(r + 7, r))
        assert all(gcd(*parts) == 1 for parts in parts_list)
        original = sum((cycle_contribution(parts) for parts in parts_list), Fraction(0))
        generic = sum((v / factorial(r - s) for s, v in B.items() if s <= r), Fraction(0))
        assert original == generic == expected_q > 0
        exceptions.append({"r": r, "n": r + 7, "partitions_checked": len(parts_list),
                           "all_partition_gcds_one": True, "Q": str(original)})
    report = {
        "status": "PASS",
        "scope": "Finite rational certificates for the ordinary mathematical all-even-r excess-seven theorem; no full target or Lean claim.",
        "fixed_excess_report_sha256": fixed_report_sha,
        "pattern_count": len(rows),
        "pattern_rows": sorted(rows, key=lambda row: (row["s"], row["nonone_parts"])),
        "B": {str(s): str(v) for s, v in sorted(B.items())},
        "B3_plus_B4": str(B[3] + B[4]),
        "twice_B5_plus_B4": str(2 * B[5] + B[4]),
        "exceptional_cycle_counts": exceptions,
    }
    path = base / "excess_seven_certificate.json"
    path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": "PASS", "path": str(path), "patterns": len(rows),
                      "exceptional_partitions": sum(row["partitions_checked"] for row in exceptions)}, sort_keys=True))


if __name__ == "__main__":
    main()
