#!/usr/bin/env python3
"""Independent portable check of the known Suranyi witness, NOT a Lean receipt.
No search, dependencies, network, approximate arithmetic, or changes to the
frozen historical certificate. Complex PSD follows from the exact outer-product
factorizations used here (all entries are real integers).
"""
import json

X = ((11, 0), (0, 14))
Y = ((4, 6), (6, 9))
Z = ((4, -6), (-6, 9))
A = (X,) * 6 + (Y, Z)
I = ((1, 0), (0, 1))


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def outer(v):
    return tuple(tuple(v[i] * v[j] for j in range(2)) for i in range(2))


def mul(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(2))
                       for j in range(2)) for i in range(2))


def power(a, n):
    r = I
    for _ in range(n):
        r = mul(r, a)
    return r


def matrix_sum(xs):
    return tuple(tuple(sum(a[i][j] for a in xs) for j in range(2)) for i in range(2))


def tr(a):
    return a[0][0] + a[1][1]


def main():
    m = len(A)
    require(m == 8 and all(len(a) == 2 and all(len(r) == 2 for r in a) for a in A),
            "wrong witness dimension")
    require(all(a[0][1] == a[1][0] for a in A), "not Hermitian")
    require(X[0][0] > 0 and X[1][1] > 0 and X[0][1] == X[1][0] == 0,
            "X must be positive definite")
    require(Y == outer((2, 3)) and Z == outer((2, -3)), "invalid PSD factors")
    s = matrix_sum(A)
    s7 = matrix_sum([power(a, m - 1) for a in A])
    sum_tr8 = sum(tr(power(a, m)) for a in A)
    ordered = I
    for a in A:
        ordered = mul(ordered, a)
    ordered_trace = tr(ordered)
    # Distinct closed form using rank-one powers, not dense matrix products.
    closed_s7 = (6 * 11**7 + 8 * 13**6, 6 * 14**7 + 18 * 13**6)
    closed_tr8 = 6 * (11**8 + 14**8) + 2 * 13**8
    closed_ordered_trace = 45 * 14**6 - 20 * 11**6
    require(s == ((74, 0), (0, 102)), "sum mismatch")
    require(s7 == ((closed_s7[0], 0), (0, closed_s7[1]))
            == ((155537498, 0), (0, 719363586)), "power sum mismatch")
    require(sum_tr8 == closed_tr8 == 11772349064, "trace sum mismatch")
    require(ordered_trace == closed_ordered_trace == 303397900, "ordered product mismatch")
    lhs = tr(mul(s, s7))
    rhs = (m - 1) * sum_tr8 + m * ordered_trace
    require((lhs, rhs, lhs - rhs) == (84884860624, 84833626648, 51233976),
            "historical witness mismatch")
    require(lhs > rhs, "not a counterexample")
    print(json.dumps({
        "target": "suranyi-matrix-trace-inequality",
        "source": "https://mathoverflow.net/a/499436",
        "m": m, "N": 2, "ordered_tuple": A,
        "psd_certificate": "positive diagonal X; Y=u*u^*, Z=v*v^* for real u=(2,3), v=(2,-3)",
        "sum": s, "sum_power_7": s7, "sum_trace_power_8": sum_tr8,
        "ordered_product_trace": ordered_trace, "lhs": lhs, "rhs": rhs,
        "violation": lhs - rhs, "exact_dense_and_closed_form_agree": True,
        "scope": "known full mathematical counterexample; no new Lean/CI/merge/prize receipt"
    }, indent=2))


if __name__ == "__main__":
    main()
