#!/usr/bin/env python3
"""One exact degree-four witness; no scan and no universal proof claim."""

from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path


def multiply(a, b, degree):
    return [sum((a[i] * b[k - i]
                 for i in range(k + 1)
                 if i < len(a) and k - i < len(b)), Q(0))
            for k in range(degree + 1)]


def reciprocal(poly, degree):
    if not poly or poly[0] != 1:
        raise ValueError("This certificate expects constant coefficient one")
    out = [Q(1)]
    for k in range(1, degree + 1):
        out.append(-sum((poly[i] * out[k - i]
                         for i in range(1, min(k + 1, len(poly)))), Q(0)))
    if multiply(poly, out, degree) != [Q(1)] + [Q(0)] * degree:
        raise AssertionError("Formal reciprocal convolution failed")
    return out


def symmetric_series(poly, degree):
    inverse = reciprocal(poly, degree)
    out = [(inverse[k] + (poly[k] if k < len(poly) else Q(0))) / 2
           for k in range(degree + 1)]
    out[0] -= 1
    return out, inverse


def value(poly, x):
    return sum((a * x ** k for k, a in enumerate(poly)), Q(0))


def rational_string(x):
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def build_result():
    degree = 4
    polynomial_by_divisor = {1: [Q(1), Q(-1)], 3: [Q(1), Q(1), Q(1)]}
    rows = []
    normalized_at_two = Q(0)
    normalized_at_four = Q(0)
    normalizer = Q(4, 3)
    for divisor, poly in polynomial_by_divisor.items():
        h, inverse = symmetric_series(poly, degree)
        defect = h[4] - h[2] / 4
        weighted = defect / divisor
        normalized_at_two += h[2] / divisor / normalizer
        normalized_at_four += h[4] / divisor / normalizer
        rows.append({
            "divisor": divisor,
            "polynomial_coefficients": [rational_string(x) for x in poly],
            "inverse_coefficients_through_degree_four": [rational_string(x) for x in inverse],
            "symmetric_coefficients_through_degree_four": [rational_string(x) for x in h],
            "h_at_two": rational_string(h[2]),
            "h_at_four": rational_string(h[4]),
            "quarter_defect": rational_string(defect),
            "weighted_quarter_defect": rational_string(weighted),
        })
    assert rows[0]["quarter_defect"] == "3/8"
    assert rows[1]["quarter_defect"] == "-5/8"
    assert normalized_at_two == Q(1, 2)
    assert normalized_at_four == Q(1, 4)
    full_defect = normalized_at_four - normalized_at_two / 4
    assert full_defect == Q(1, 8)

    x = Q(1, 2)
    prime_poly = polynomial_by_divisor[3]
    c_x, c_x2 = value(prime_poly, x), value(prime_poly, x * x)
    h_x, h_x2 = (c_x + 1 / c_x) / 2 - 1, (c_x2 + 1 / c_x2) / 2 - 1
    real_defect = h_x - h_x2 / 4
    assert c_x > c_x2 > 1
    assert h_x == Q(9, 56) and h_x2 == Q(25, 672)
    assert real_defect == Q(407, 2688) and real_defect > 0

    return {
        "status": "PASS",
        "scope": "Exact single ambient-modulus witness m=2; universal prime statements proved in accompanying prose",
        "repository": "tharunekam/open-math-agents",
        "coefficient_method": "Formal reciprocal recurrence and exact convolution through degree four",
        "m": 2,
        "common_odd_modulus": 3,
        "common_odd_normalizer": "4/3",
        "rows": rows,
        "A_two": rational_string(normalized_at_two),
        "A_four": rational_string(normalized_at_four),
        "full_quarter_defect": rational_string(full_defect),
        "prime_three_real_evaluation": {
            "x": rational_string(x),
            "H_at_x": rational_string(h_x),
            "H_at_x_squared": rational_string(h_x2),
            "quarter_defect": rational_string(real_defect),
        },
        "universal_sequence_inequality_proved": False,
        "lean_invoked": False,
        "degree_or_prime_scan": False,
    }


def main():
    path = Path(__file__).resolve().with_name("EXACT_WITNESS.json")
    data = (json.dumps(build_result(), indent=2, sort_keys=True) + "\n").encode()
    if path.exists() and path.read_bytes() != data:
        raise RuntimeError("Existing witness differs; refuse to overwrite frozen evidence")
    if not path.exists():
        path.write_bytes(data)
    print(json.dumps({"status": "PASS", "file": path.name,
                      "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}, sort_keys=True))


if __name__ == "__main__":
    main()
