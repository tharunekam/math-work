"""Uniform exact rational box comparisons for CONTINUOUS_SURPLUS_UNIQUENESS.md."""
from collections import Counter
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import json


def power_envelope(K, lo, hi):
    z = (hi + F(1, 2)) / (K - 1)
    return (F(5, 6) * (lo + F(1, 2)) / ((lo - F(1, 2)) * (lo + 1))
            * (K + hi) / (K - 1) * (1 + z) * (2 + z))


def compare_finite(K, lo, hi, t, large):
    if large and power_envelope(K, lo, hi) < 1:
        return "series"
    gap = (K + hi) * t / (K * (K - 1))
    xr = hi / K + gap
    xl = lo / K + (K + lo) * t / (K * (K - 1))
    mr = K + hi + 1
    c = [(s, s*lo - (K+1-s)*xl) for s in range(2, K+1)]
    assert all(cs > 0 for _, cs in c)
    loss = gap * sum((K+1-s)/cs for s, cs in c)
    if loss < 1:
        return "trajectory"
    beta = 2 / (xr*(xr+2))
    S = sum(s*(mr-s)**2/(mr-1)*(xr+1)/(xr+s)/(cs*(cs+xl+s)) for s, cs in c)
    if S < beta:
        return "mean_loss"
    p = xr*(mr-1)/(mr*(1+xr))
    M = K*p/(1-(1-p)**K)
    terminal = K/(mr-1)*(K/M-1)
    if 1/gap + terminal > M*(S-beta):
        return "terminal_gain"
    return None


def uniform_lower(lo, hi):
    t = F(3, 5)
    w = 100*(hi+t)/99
    g = sum(1/((lo*j-t)*((lo+1)*j+1-t)) for j in range(1, 11))
    g += 1/(lo*(lo+1)*(10-t/lo))
    S = (1+hi/100)*(1+w/100)*g
    beta = 2/(w*(2+w/100))
    first = 99/((100+hi)*t)
    poly = sum(w**j/factorial(j) for j in range(6))
    M = w*poly/(poly-1)
    assert M < 100
    terminal = (1/M-F(1, 100))/(1+hi/100)
    return first + terminal - M*max(0, S-beta)


def cover(lo, hi, test, leaves, depth=0):
    result = test(lo, hi)
    if result:
        leaves[result, depth] += 1
        return
    assert depth < 14, (lo, hi)
    mid = (lo+hi)/2
    cover(lo, mid, test, leaves, depth+1)
    cover(mid, hi, test, leaves, depth+1)


def main():
    rows = {}
    intervals = {}
    leaves = Counter()
    for K in range(2, 100):
        t = F(2, 3) if K < 4 else F(3, 5)
        cover(F(1), F(2), lambda lo, hi: compare_finite(K, lo, hi, t, False), leaves)
    rows["one_to_two_finite"] = sorted([method, d, count] for (method, d), count in leaves.items())
    uniform = [uniform_lower(1+F(i, 32), 1+F(i+1, 32)) for i in range(32)]
    assert min(uniform) > 0
    intervals["one_to_two_unbounded"] = {"K_min": 100, "boxes": 32,
        "minimum_derivative_over_K_lower": str(min(uniform)),
        "minimum_box_index_counting_from_zero": uniform.index(min(uniform))}
    leaves.clear()
    pairs = 0
    for K in range(3, 1702):
        for i in range(2, min(16, K)):
            pairs += 1
            cover(F(i), F(i+1), lambda lo, hi: compare_finite(K, lo, hi, F(1,2), True), leaves)
    rows["two_to_sixteen_finite"] = sorted([method, d, count] for (method, d), count in leaves.items())
    output = {"integer_K_unit_parameter_boxes_above_two": pairs,
              "finite_leaf_counts_by_certificate_and_bisection_depth": rows, **intervals}
    Path(__file__).with_name("CONTINUOUS_SURPLUS_RECEIPT.json").write_text(json.dumps(output, indent=2)+"\n")
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
