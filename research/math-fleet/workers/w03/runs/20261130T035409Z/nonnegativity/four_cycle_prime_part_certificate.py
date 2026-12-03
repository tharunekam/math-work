#!/usr/bin/env python3
"""Small interface checks for the complete prime-part subgroup theorem."""
from collections import Counter, defaultdict
from fractions import Fraction
from math import factorial, gcd, lcm, prod
from pathlib import Path
import json

from certificates import normalized_finite_data, finite_moment
from explore_groups import factor, moment, partitions_exact
from fixed_excess_certificates import check_frozen_sources, FROZEN_HASHES


def kernel(parts):
    prime_counts = Counter()
    for a in parts:
        prime_counts.update(p for p, _ in factor(a))
    return prod((Fraction(p + (-1)**nu * (p - 1)**nu, p + 1)
                 for p, nu in prime_counts.items()), start=Fraction(1))


def main():
    check_frozen_sources()
    p = 5
    n = 3 * p + 1
    ds, S, ram, _ = normalized_finite_data(n)
    subtotals = defaultdict(Fraction)
    rows = []
    for parts in partitions_exact(n, 4):
        multiplicity = parts.count(p)
        if not multiplicity:
            continue
        direct = finite_moment(parts, ds, S, ram)
        assert direct == moment(parts)
        assert gcd(*parts) == 1
        counts = Counter(parts)
        z = prod(k**m * factorial(m) for k, m in counts.items())
        contribution = direct / z
        subtotals[multiplicity] += contribution
        rows.append({"parts": parts, "multiplicity_of_p": multiplicity,
                     "moment": str(direct), "contribution": str(contribution)})
    assert dict(subtotals) == {
        1: Fraction(127, 26880), 2: Fraction(7, 450), 3: Fraction(-59, 4500),
    }
    total = sum(subtotals.values(), Fraction(0))
    assert total == Fraction(14453, 2016000) > 0

    N = 2 * p + 1
    ordered_triple_sum = Fraction(0)
    reciprocal_lcm_sum = Fraction(0)
    canonical_parameters = set()
    triple_count = 0
    for a in range(1, N):
        for b in range(1, N - a):
            c = N - a - b
            triple_count += 1
            g = gcd(a, b, c)
            aa, bb, cc = a // g, b // g, c // g
            u, v, w = gcd(aa, bb), gcd(aa, cc), gcd(bb, cc)
            assert gcd(u, v) == gcd(v, w) == gcd(w, u) == 1
            A, B, C = aa // (u * v), bb // (u * w), cc // (v * w)
            assert (a, b, c) == (g * u * v * A, g * u * w * B, g * v * w * C)
            assert lcm(a, b, c) == g * u * v * w * A * B * C
            params = (g, u, v, w, A, B, C)
            assert params not in canonical_parameters
            canonical_parameters.add(params)
            term = Fraction(1, lcm(a, b, c))
            reciprocal_lcm_sum += term
            K = kernel((a, b, c))
            assert abs(K) / (a * b * c) <= term
            if p not in (a, b, c):
                assert all(x % p for x in (a, b, c))
                ordered_triple_sum += K / (a * b * c)
    H_N = sum((Fraction(1, j) for j in range(1, N + 1)), Fraction(0))
    assert reciprocal_lcm_sum <= H_N**7
    assert ordered_triple_sum / (6 * p * (p + 1)) == subtotals[1]

    pair_sum = Fraction(0)
    pair_gcd_sum = Fraction(0)
    N2 = p + 1
    for a in range(1, N2):
        b = N2 - a
        K = kernel((a, b))
        assert 0 < K <= gcd(a, b)
        pair_gcd_sum += Fraction(gcd(a, b), a * b)
        if p not in (a, b):
            pair_sum += K / (a * b)
    j2 = Fraction(p * p - p + 1, p + 1)
    assert j2 * pair_sum / (4 * p * p) == subtotals[2]
    assert pair_gcd_sum == Fraction(2, N2) * sum(
        (Fraction(gcd(a, N2), a) for a in range(1, N2)), Fraction(0))

    # These are the exact integer margins used after the analytic monotonicity
    # argument. No huge prime is constructed and no large-index sum is run.
    threshold = 2**48
    assert Fraction(51**7, threshold) < Fraction(1, 64)
    assert Fraction(300, 2**24) < Fraction(1, 64)
    assert Fraction(-1, 12) + Fraction(1, 192) == Fraction(-5, 64)
    report = {
        "status": "PASS",
        "scope": "Small finite interface checks for the proved eventual-negative prime-part subgroup; no Q4 or catalog counterexample claim.",
        "frozen_source_sha256": FROZEN_HASHES,
        "p": p, "n": n,
        "group_partitions": rows,
        "group_partition_count": len(rows),
        "individual_divisor_products": len(rows) * len(ds),
        "multiplicity_subtotals": {str(t): str(v) for t, v in sorted(subtotals.items())},
        "group_total": str(total),
        "ordered_triple_parameter_checks": triple_count,
        "ordered_triple_reciprocal_lcm_sum": str(reciprocal_lcm_sum),
        "ordered_triple_harmonic_bound": str(H_N**7),
        "ordered_pair_gcd_sum": str(pair_gcd_sum),
        "explicit_threshold": threshold,
        "threshold_inequality_1": str(Fraction(51**7, threshold)),
        "threshold_inequality_2": str(Fraction(300, 2**24)),
    }
    path = Path(__file__).with_name("four_cycle_prime_part_certificate.json")
    path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": "PASS", "path": str(path),
                      "group_partitions": len(rows), "canonical_lcm_parameter_checks": triple_count,
                      "individual_divisor_products": len(rows) * len(ds)}, sort_keys=True))


if __name__ == "__main__":
    main()
