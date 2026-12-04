"""Exact square-10 boundary certificate for the Wastlund recurrence.

This checks a finite rational polynomial. It is not a Lean proof of the
registered all-dimension integral theorem. No floating-point roots are used.
"""
from fractions import Fraction as F
from pathlib import Path
import hashlib
import json
import math
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "wastlund-spectral"))
from spectral_trace_series import traces


def digest(values):
    raw = "\n".join(str(v) for v in values).encode()
    return hashlib.sha256(raw).hexdigest()


def original_series(k, order):
    """Independent direct formal-series implementation of recurrence (41)."""
    rows = {(0, 0): [F(1)] + [F(0)] * order}
    zero = [F(0)] * (order + 1)
    poles = []
    for i in range(1, k + 1):
        for j in range(i + 1):
            prev = rows.get((i - 1, j), zero)
            diag = rows.get((i - 1, j - 1), zero)
            left = rows.get((i, j - 1), zero)
            out = []
            for r in range(order + 1):
                if i == j:
                    out.append(diag[r] + (F(k, i) * left[r - 1] if r else 0))
                else:
                    b = prev[r] / (k - j) + diag[r]
                    if r:
                        b += F(k * (i - j), i * (k - j)) * out[r - 1]
                        b += F(k * (i - j + 1), i) * left[r - 1]
                    out.append(b)
            rows[i, j] = out
            if j < i:
                poles.append(F(k * (i - j), i * (k - j)))
    return rows[k, k], poles


def main():
    k = 10
    n = k * (k - 1) // 2
    d = k * (k + 1) // 2
    power_traces = traces(k, k, k, n)
    p = [F(1)]
    for r in range(1, n + 1):
        p.append(-sum(p[r - j] * power_traces[j - 1]
                      for j in range(1, r + 1)) / r)

    # Independently reconstruct the same polynomial by clearing every
    # triangular denominator in the original formal power series.
    f, poles = original_series(k, d)
    den = [F(1)]
    for a in poles:
        new = den + [F(0)]
        for j, c in enumerate(den):
            new[j + 1] -= a * c
        den = new
    cleared = [sum(den[j] * f[r - j] for j in range(r + 1))
               for r in range(d + 1)]
    assert cleared[:n + 1] == p
    assert all(v == 0 for v in cleared[n + 1:])

    # q(s)=P(1-s), descending coefficient order. Its positive roots in
    # the right half-plane correspond to P zeros with Re(u)<1.
    q = [(-1) ** r * sum(math.comb(j, r) * p[j]
                          for j in range(r, n + 1))
         for r in range(n + 1)][::-1]
    assert all(c > 0 for c in q)
    common_den = math.lcm(*(v.denominator for v in q))
    primitive = [int(v * common_den) for v in q]
    common_gcd = math.gcd(*primitive)
    primitive = [v // common_gcd for v in primitive]

    width = (n + 2) // 2
    rows = [q[::2], q[1::2]]
    for row in rows:
        row.extend([F(0)] * (width - len(row)))
    while len(rows) < n + 1:
        old, prev = rows[-2:]
        assert prev[0] != 0
        rows.append([(prev[0] * old[j + 1] - old[0] * prev[j + 1]) / prev[0]
                     for j in range(width - 1)] + [F(0)])
    leading = [r[0] for r in rows]
    signs = [1 if x > 0 else -1 if x < 0 else 0 for x in leading]
    assert all(signs)
    assert [j for j, x in enumerate(signs) if x < 0] == [12]
    changes = sum(a != b for a, b in zip(signs, signs[1:]))
    assert changes == 2

    # The same p coefficients give the monic characteristic polynomial
    # lambda^n P(1/lambda). Exact Schur recursion proves its roots lie
    # strictly inside |lambda|<1, so every zero of P has |u|>1.
    schur = p[:]
    reflections = []
    while len(schur) > 1:
        leading, trailing = schur[0], schur[-1]
        assert leading != 0 and abs(trailing) < abs(leading)
        reflections.append(trailing / leading)
        norm = leading ** 2 - trailing ** 2
        schur = [(leading * schur[j] - trailing * schur[-1 - j]) / norm
                 for j in range(len(schur) - 1)]
    assert len(reflections) == n

    print(json.dumps({
        "status": "PASS_EXACT_RATIONAL_CERTIFICATE",
        "parameters": {"k": k, "m": k, "n": k},
        "degree": n,
        "scope": "Recurrence polynomial: square 10 refutes the stronger Re(u)<1 half-plane, while all its zeros satisfy |u|>1. No all-k or Lean-integral claim.",
        "independent_reconstruction": {
            "method": "Original triangular series times its full denominator",
            "series_order": d,
            "numerator_coefficients_equal": True,
            "all_coefficients_degree_46_through_55_zero": True},
        "primitive_q_coefficients_descending": [str(v) for v in primitive],
        "routh": {"zero_pivots": 0, "first_column_signs": signs,
                  "right_halfplane_zeros": changes,
                  "first_column_sha256": digest([r[0] for r in rows])},
        "schur": {"strict_steps": len(reflections), "all_roots_strictly_inside_disk": True,
                  "reflection_sequence_sha256": digest(reflections)},
        "p_ascending_coefficients_sha256": digest(p)
    }, indent=2))


if __name__ == "__main__":
    main()
