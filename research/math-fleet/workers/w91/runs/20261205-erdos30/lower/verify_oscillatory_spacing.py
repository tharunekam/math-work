#!/usr/bin/env python3
"""Verify the 1/5000 spacing excess using only integer and rational arithmetic."""
from fractions import Fraction as F
from math import isqrt
import json

DELTA = F(1, 5000)
H = F(1, 2_000_000)
C = F(59, 100)
WEIGHTS = (2, 5, 7, 8, 9, 9, 8, 7, 5, 2)


def coefficient_bound(j, alpha):
    """Return a bound for the cumulative Fourier error divided by t."""
    e = DELTA + H
    if j == 1:
        return 2 * e
    a = F(1, 2) + e
    b = j + F(1, 2) - C
    kappa = b + F(1, 4)
    p = (e - alpha) / (C - a) - e
    upper_without_height = 2 * e
    upper_with_height = 2 * e + kappa * p
    for s in range(2, j + 1):
        threshold = F(s, 2) - H
        assert threshold > C
        upper_without_height += alpha * s * 2 * C / threshold
        ratio = max((2 * C + kappa) / threshold, kappa / (threshold - C))
        upper_with_height += alpha * s * ratio
    assert upper_with_height >= upper_without_height
    return upper_with_height


def spectral_certificate():
    e = DELTA + H
    assert F(1, 2) + e < C < 1 - H
    n = len(WEIGHTS)
    corr = [sum(WEIGHTS[i] * WEIGHTS[i+j] for i in range(n-j)) for j in range(n)] + [0]
    coefficient_enclosures = []
    for j in range(1, n):
        left, right = corr[j:j+2]
        square = left**2 + left * right + right**2
        floor = isqrt(10000 * square)
        ceiling = F(floor + (floor**2 < 10000 * square), 100)
        assert ceiling**2 >= square
        coefficient_enclosures.append(ceiling)
    t_upper = F(176, 21)
    sqrt_three_lower = F(433, 250)
    assert sqrt_three_lower**2 < 3
    model = corr[0] - 2 * sqrt_three_lower / t_upper * sum(corr[1:])
    endpoints = []
    for alpha in (F(0), e):
        errors = [coefficient_bound(j, alpha) for j in range(1, n)]
        upper = model + 2 * t_upper * sum(a*b for a, b in zip(coefficient_enclosures, errors))
        assert upper < 0
        endpoints.append({"alpha": str(alpha), "fourier_error_divided_by_t": list(map(str, errors)),
                          "gram_upper": str(upper), "decimal_for_display": float(upper)})
    return {"delta": str(DELTA), "smoothing_half_width_bound": str(H), "cut": str(C),
            "frequency": "8*pi/3", "weights": list(WEIGHTS), "autocorrelations": corr[:-1],
            "coefficient_enclosures": list(map(str, coefficient_enclosures)), "endpoints": endpoints}


def triangular_floor(m):
    return (isqrt(8*m + 1) - 1) // 2


def short_difference_sum(m):
    t = triangular_floor(m)
    triangular = t * (t+1) // 2
    return t * (t+1) * (2*t+1) // 6 + (m - triangular) * (t+1)


def finite_seam():
    denominator = DELTA.denominator
    min_singer = None
    min_bose = None
    for n in range(2, 1_000_001):
        qsum = short_difference_sum(n // 2)
        singer = denominator * qsum - (n*n + n + 1 + denominator//2)
        assert singer > 0
        min_singer = min(min_singer, (singer, n)) if min_singer else (singer, n)
        if n >= 4:
            bose = denominator * qsum - (n*n - 1 + (denominator//2) * (n-1))
            assert bose > 0
            min_bose = min(min_bose, (bose, n)) if min_bose else (bose, n)
    assert 5000 * 3 * 5 > 7501 * 8
    return {"singer_orders": [2, 1_000_000], "minimum_singer_margin_and_order": min_singer,
            "bose_orders": [4, 1_000_000], "minimum_bose_margin_and_order": min_bose,
            "bose_order_3_minimum_gap": 5, "spectral_tail_from_order": 1_000_001}


if __name__ == "__main__":
    print(json.dumps({"spectral": spectral_certificate(), "finite_seam": finite_seam()}, indent=2))
