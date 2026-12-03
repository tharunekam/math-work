"""Bounded checks for the ordinary proof in conditional-localizer-certificate.md.

Finite checks and floating LP diagnostics do not establish the asymptotic claims;
those follow from the explicit dual proof in the companion note.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path


def exact_checks(max_d: int = 40) -> dict:
    load_count = 0
    for D in range(2, max_d + 1):
        S = [sum(abs(i - z) for i in range(D + 1)) for z in range(D + 1)]
        total = D * (D + 1) * (D + 2) // 3
        assert sum(S) == total
        pairs = sum(b - a for a, b in combinations(range(D + 1), 2))
        triples = sum(c - a for a, b, c in combinations(range(D + 1), 3))
        aps = sum(c - a for a, b, c in combinations(range(D + 1), 3) if a + c == 2 * b)
        assert pairs == Fraction(total, 2)
        assert triples == Fraction(total * (D - 1), 4)
        ap_ratio = Fraction(1, 4) if D % 2 == 0 else Fraction(1, 4) - Fraction(3, 4 * D * (D + 2))
        assert Fraction(aps, total) == ap_ratio
        for z in range(D + 1):
            for d in range(1, D + 1):
                full = sum(max(i + d, z) - min(i, z) for i in range(D - d + 1))
                rhs_twice = d * (D - d + 1) - sum(abs(j - z) + abs(D - j - z) for j in range(d))
                assert 2 * (full - S[z]) == rhs_twice
                assert full <= S[z]
                nondegenerate = sum(
                    max(i + d, z) - min(i, z)
                    for i in range(D - d + 1)
                    if z not in (i, i + d)
                )
                endpoints = int(z <= D - d) + int(z >= d)
                assert nondegenerate + d * endpoints == full
                load_count += 1
    return {"max_D": max_d, "exact_load_instances": load_count, "all_assertions_passed": True}


def finite_lp(n: int) -> dict:
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix

    D = n - 1
    n_beta = n * D
    rr, cc, vv, bounds = [], [], [], []
    row = 0
    for z in range(n):
        for d in range(1, D + 1):
            rr.append(row)
            cc.append(z * D + d - 1)
            vv.append(1.0)
        rr.append(row)
        cc.append(n_beta)
        vv.append(-1.0)
        bounds.append(0.0)
        row += 1
    for a, b, c in combinations(range(n), 3):
        for z, d in ((a, c - b), (b, c - a), (c, b - a)):
            rr.append(row)
            cc.append(z * D + d - 1)
            vv.append(-1.0)
        bounds.append(-1.0)
        row += 1
    mat = coo_matrix((vv, (rr, cc)), shape=(row, n_beta + 1)).tocsr()
    objective = np.zeros(n_beta + 1)
    objective[-1] = 1.0
    result = linprog(objective, A_ub=mat, b_ub=np.array(bounds), bounds=(0, None), method="highs")
    assert result.success, result.message
    residual = np.array(bounds) - mat @ result.x
    return {
        "n": n,
        "D": D,
        "B": float(result.fun),
        "B_over_D": float(result.fun / D),
        "minimum_numerical_slack": float(residual.min()),
        "proved_dual_lower_bound": str(Fraction(D - 1, 4)),
        "status": "floating diagnostic only; no exact optimum claimed",
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--lp", action="store_true", help="also run four small LP diagnostics")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = {"exact_checks": exact_checks()}
    if args.lp:
        result["finite_lp"] = [finite_lp(n) for n in (7, 12, 20, 32)]
    rendered = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(rendered)
    print(rendered, end="")


if __name__ == "__main__":
    main()
