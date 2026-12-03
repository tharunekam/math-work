#!/usr/bin/env python3
"""Exact, predeclared degree-77 U/V balance; no degree or modulus search.

All arrays below are temporary truncated formal series needed for this one
endpoint.  Two different small-prime cutoffs cross-check the factorization.
The lower-degree prime-power terms are also checked by literal divisor sums.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations
from math import prod, isqrt
import json


def primes(n: int) -> list[int]:
    return [p for p in range(2, n + 1)
            if all(p % q for q in range(2, isqrt(p) + 1))]


def subsets(items: list[int]):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def factor_product(selected: tuple[int, ...], degree: int, inverse=False):
    """R_b=prod_(e|b)(1-x^e)^mu(e), or its inverse, over Z[[x]]."""
    result = [1] + [0] * degree
    for part in subsets(list(selected)):
        e = prod(part)
        if e > degree:
            continue
        exponent = (-1 if len(part) % 2 else 1) * (-1 if inverse else 1)
        if exponent == 1:
            for k in range(degree, e - 1, -1):
                result[k] -= result[k - e]
        else:
            for k in range(e, degree + 1):
                result[k] += result[k - e]
    return result


def sparse_product(a: list[int], factor: dict[int, int]) -> list[int]:
    degree = len(a) - 1
    out = [0] * (degree + 1)
    for shift, value in factor.items():
        if value:
            for k in range(degree - shift + 1):
                out[k + shift] += value * a[k]
    return out


def completed_pair(degree: int, cutoff: int, forced=()):
    """Return coefficients of E[R_D], E[R_D^-1], conditional on forced primes.

    Every prime <=degree is present in the probability model.  Distinct primes
    above cutoff must have product >degree.  Forced primes >degree are inert.
    """
    ps = primes(degree)
    fixed = set(forced) & set(ps)
    assert set(forced) <= set(primes(max([degree, *forced], default=degree)))
    small = [p for p in ps if p <= cutoff]
    large = [p for p in ps if p > cutoff]
    assert all(p * q > degree for p, q in combinations(large, 2))
    varying_small = [p for p in small if p not in fixed]
    fixed_small = [p for p in small if p in fixed]
    denominator = prod(p + 1 for p in ps if p not in fixed)
    total_r = [0] * (degree + 1)
    total_v = [0] * (degree + 1)
    core_endpoints = []
    for chosen in subsets(varying_small):
        core = tuple(sorted([*fixed_small, *chosen]))
        core_weight = prod(p for p in varying_small if p not in chosen)
        r = factor_product(core, degree)
        v = factor_product(core, degree, inverse=True)
        weighted_r, weighted_v = r[:], v[:]
        for p in large:
            numerator_r = {p * j: v[j] for j in range(degree // p + 1)}
            numerator_v = {p * j: r[j] for j in range(degree // p + 1)}
            if p not in fixed:
                numerator_r[0] += p
                numerator_v[0] += p
            weighted_r = sparse_product(weighted_r, numerator_r)
            weighted_v = sparse_product(weighted_v, numerator_v)
        for k in range(degree + 1):
            total_r[k] += core_weight * weighted_r[k]
            total_v[k] += core_weight * weighted_v[k]
        core_endpoints.append({
            "small_core": prod(core),
            "weighted_R_degree_numerator": str(core_weight * weighted_r[degree]),
            "weighted_V_degree_numerator": str(core_weight * weighted_v[degree]),
            "weighted_twice_H_degree_numerator": str(
                core_weight * (weighted_r[degree] + weighted_v[degree]))})
    assert total_r[0] == denominator == total_v[0]
    if degree >= 1:
        assert total_r[1] == -denominator and total_v[1] == denominator
    return ([Fraction(a, denominator) for a in total_r],
            [Fraction(a, denominator) for a in total_v], core_endpoints)


def literal_squarefree_H(degree: int, forced=()) -> Fraction:
    """Small verification only: sum each literal C_d and C_d^-1 separately."""
    ps = primes(degree)
    fixed = set(forced) & set(ps)
    denominator = prod(p + 1 for p in ps if p not in fixed)
    total = 0
    for chosen in subsets([p for p in ps if p not in fixed]):
        core = tuple(sorted([*fixed, *chosen]))
        weight = prod(p for p in ps if p not in fixed and p not in chosen)
        c = [1] + [0] * degree
        c_inv = [1] + [0] * degree
        for sub in subsets(list(core)):
            e = prod(sub)
            if e > degree:
                continue
            mu_quotient = -1 if (len(core) - len(sub)) % 2 else 1
            for arr, sign in [(c, mu_quotient), (c_inv, -mu_quotient)]:
                if sign == 1:
                    for k in range(degree, e - 1, -1):
                        arr[k] -= arr[k - e]
                else:
                    for k in range(e, degree + 1):
                        arr[k] += arr[k - e]
        total += weight * (c[degree] + c_inv[degree])
    return Fraction(total, 2 * denominator)


def endpoint(degree, pair):
    r, v, _ = pair
    return {"u_n": sum(r), "u_previous": sum(r[:-1]), "v_n": v[degree],
            "R_n": r[degree], "squarefree_H_n": (r[degree] + v[degree]) / 2}


def main():
    n = 77
    a = completed_pair(n, 8)
    b = completed_pair(n, 13)
    ea, eb = endpoint(n, a), endpoint(n, b)
    assert ea == eb
    assert ea["u_n"] + ea["v_n"] > ea["u_previous"]
    assert ea["u_n"] > 0 and ea["v_n"] > 0
    assert 0 < -ea["R_n"] < Fraction(1, 18)
    assert ea["v_n"] > Fraction(1, 6)

    low_r, low_v, _ = completed_pair(4, 2)
    assert low_r[4] == Fraction(1, 12)
    assert low_v[4] == Fraction(5, 12)
    t4 = (low_r[4] - low_v[4]) / 2
    h11 = literal_squarefree_H(11)
    assert h11 == Fraction(1, 16) and t4 == -Fraction(1, 6)
    assert h11 + Fraction(7, 8) * t4 == -Fraction(1, 12)

    correction_terms = []
    for dilation, lower_degree, forced in [(7, 11, (7,)), (11, 7, (11,)),
                                          (77, 1, (7, 11))]:
        low = completed_pair(lower_degree, isqrt(lower_degree), forced)
        h = endpoint(lower_degree, low)["squarefree_H_n"]
        assert h == literal_squarefree_H(lower_degree, forced)
        coefficient = Fraction(1, dilation * prod(p + 1 for p in forced))
        correction_terms.append({"dilation": dilation, "lower_degree": lower_degree,
            "forced_primes": list(forced), "conditional_H": str(h),
            "factor": str(coefficient), "contribution": str(coefficient * h)})
    correction = sum(Fraction(row["contribution"]) for row in correction_terms)
    full = ea["squarefree_H_n"] + correction
    assert full > 0
    print(json.dumps({
        "status": "PASS", "scope": "one predeclared endpoint n=77; no search",
        "degree": n, "all_primes": primes(n), "cutoffs_cross_checked": [8, 13],
        "small_core_counts": [len(a[2]), len(b[2])],
        "integer_weight_denominator": str(prod(p + 1 for p in primes(n))),
        "squarefree_coefficients": {k: str(v) for k, v in ea.items()},
        "balance_margin": str(ea["u_n"] + ea["v_n"] - ea["u_previous"]),
        "simple_payment_bounds": {"negative_R_77_magnitude": "< 1/18",
                                   "V_77": "> 1/6", "squarefree_H_77": "> 1/18"},
        "forced_prime_recurrence_inputs": {"H_squarefree_11": str(h11),
            "R_4": str(low_r[4]), "V_4": str(low_v[4]), "T_4": str(t4)},
        "prime_power_terms": correction_terms, "prime_power_correction": str(correction),
        "full_catalogue_normalized_e_77": str(full),
        "degree_77_core_contributions_cutoff_8": a[2],
        "universal_sign_asserted": False, "lean_asserted": False}, indent=2))


if __name__ == "__main__":
    main()
