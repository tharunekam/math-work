"""Rational h-adic rank audit for the mixed Pell surface, independent of residue fields."""

import json
import math
from fractions import Fraction as F
from pathlib import Path

import sympy as sp


def square_root(series, constant):
    out = [F(constant)]
    assert series[0] == constant**2
    for i in range(1, len(series)):
        cross = sum(out[j] * out[i - j] for j in range(1, i))
        out.append((series[i] - cross) / (2 * constant))
    return out


def series(precision, alpha):
    # u²=h+27, so h²/(4u²) is a scalar series in h over Q.
    e = [F(0)] * precision
    for j in range(2, precision):
        e[j] = F((-1) ** (j - 2), 4 * 27 ** (j - 1))
    first = [-v for v in e]
    first[0] += 1
    third = [-v for v in e]
    third[0] += 9
    if alpha:
        a = [324, 12, 1]
        third = [
            sum(a[k] * third[j - k] for k in range(min(2, j) + 1))
            for j in range(precision)
        ]
    return square_root(first, 1), square_root(third, 54 if alpha else 3)


def integer_row(values):
    den = math.lcm(*[x.denominator for x in values])
    row = [int(x * den) for x in values]
    div = math.gcd(*row)
    return [v // div for v in row] if div else row


def matrix(d, alpha, odd):
    prec = d + 2
    first, third = series(prec, alpha)
    bound = (prec - 2 * alpha - odd) // 2
    third_bound = (prec - odd) // 2
    rows = []
    for multiplier, allowed in [(first, bound), (third, third_bound)]:
        for j in range(allowed + 1, prec):
            rows.append(integer_row([
                multiplier[j - k] if 0 <= j - k < prec else F(0)
                for k in range(bound + 1)
            ]))
    return sp.Matrix(rows)


def main():
    h, W = sp.symbols("h W")
    records = []
    candidates = []
    for d in range(2, 35, 2):
        for alpha in [0, 1]:
            channels = []
            for odd in [0, 1]:
                mat = matrix(d, alpha, odd)
                # DomainMatrix uses exact integers and rationals; no modular ranks.
                kernel = mat.to_DM().nullspace().to_Matrix()
                rank = mat.cols - kernel.rows
                channels.append({
                    "parity": "odd" if odd else "even", "rows": mat.rows,
                    "columns": mat.cols, "rank": rank, "nullity": kernel.rows,
                })
                if kernel.rows:
                    normalized = []
                    for j in range(kernel.rows):
                        values = list(kernel.row(j))
                        lead = next(v for v in reversed(values) if v)
                        values = [v / lead for v in values]
                        normalized.append([str(v) for v in values])
                        if not odd and kernel.rows == 1:
                            Y = sum(v * h**i for i, v in enumerate(values))
                            A = h**2 + 12 * (h + 27)
                            X = sp.cancel((A**alpha * Y**2 - h**(d+2)) / (4*(h+27)*h**d))
                            X_on_W = sp.factor(X.subs(h, 54/(W-1)))
                            row = {"d": d, "alpha": alpha, "Y_even_monic": str(Y),
                                   "x_in_W": str(X_on_W)}
                            Wv = 26
                            xv = X_on_W.subs(W, Wv)
                            vals = [1 + k*xv for k in [6, 25, 56]]
                            row["witness_check_z5_W26"] = {
                                "x": str(xv), "all_three_factors": list(map(str, vals)),
                                "first_factor_square": bool(sp.integer_nthroot(vals[0], 2)[1])
                                if vals[0].is_Integer and vals[0] >= 0 else False,
                                "product_square": bool(sp.integer_nthroot(sp.prod(vals), 2)[1])
                                if sp.prod(vals).is_Integer and sp.prod(vals) >= 0 else False,
                            }
                            candidates.append(row)
                    channels[-1]["nullspace_monic"] = normalized
            records.append({"d": d, "alpha": alpha, "channels": channels})
    expected = [(2, 0, "even", 2), (6, 0, "even", 1)]
    surviving = [
        (case["d"], case["alpha"], channel["parity"], channel["nullity"])
        for case in records for channel in case["channels"] if channel["nullity"]
    ]
    assert surviving == expected
    assert len(candidates) == 1
    assert candidates[0]["witness_check_z5_W26"]["first_factor_square"] is False
    result = {"ring": "exact Q, rows scaled to primitive Z", "records": records,
              "candidate_lines": candidates, "sympy_version": sp.__version__}
    dest = Path(__file__).with_name("exact-rank.json")
    dest.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"cases": len(records), "channels": 2*len(records),
                      "candidate_lines": candidates}, indent=2))


if __name__ == "__main__":
    main()
