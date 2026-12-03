#!/usr/bin/env python3
"""Independent integer-polynomial replay of the predetermined degree 77.

No author modules are imported. Build each core directly from its squarefree
divisor factors, and retain integer probability numerators until the final
division. The replay uses threshold 11, unlike the author's 8 and 13.
"""
from fractions import Fraction
from pathlib import Path
from math import prod, isqrt
import hashlib
import json


def primes_through(n):
    return [p for p in range(2, n + 1)
            if all(p % q for q in range(2, isqrt(p) + 1))]


def signed_divisors(selected):
    terms = [(1, 1)]
    for p in selected:
        terms += [(d * p, -mu) for d, mu in list(terms)]
    return terms


def literal_product(selected, degree, inverse=False):
    """Product of (1-x^d)^(+/-mu(d)) using one-factor recurrences."""
    out = [1] + [0] * degree
    for d, mu in signed_divisors(selected):
        if d > degree:
            continue
        exponent = -mu if inverse else mu
        if exponent == 1:
            for i in range(degree, d - 1, -1):
                out[i] -= out[i - d]
        else:
            assert exponent == -1
            for i in range(d, degree + 1):
                out[i] += out[i - d]
    return out


def sparse_multiply(poly, terms):
    degree = len(poly) - 1
    out = [0] * (degree + 1)
    for shift, coefficient in terms:
        if coefficient:
            for i in range(degree - shift + 1):
                out[i + shift] += coefficient * poly[i]
    return out


def complete_pair(degree, cutoff, forced=()):
    """Exact conditional R/F mean; all primes through degree are retained."""
    assert degree >= 1
    all_primes = primes_through(degree)
    forced_all = set(forced)
    assert all(p >= 2 and primes_through(p)[-1] == p for p in forced_all)
    forced_active = forced_all.intersection(all_primes)
    small = [p for p in all_primes if p <= cutoff]
    large = [p for p in all_primes if p > cutoff]
    assert len(large) < 2 or large[0] * large[1] > degree
    denominator = prod(p + 1 for p in all_primes if p not in forced_active)
    total_r = [0] * (degree + 1)
    total_f = [0] * (degree + 1)
    rows = []
    for mask in range(1 << len(small)):
        chosen = [p for i, p in enumerate(small) if mask & (1 << i)]
        if not forced_active.intersection(small).issubset(chosen):
            continue
        weight = prod(p for p in small if p not in chosen)
        r_core = literal_product(chosen, degree)
        f_core = literal_product(chosen, degree, inverse=True)
        r_poly, f_poly = list(r_core), list(f_core)
        for p in large:
            constant = 1 if p in forced_active else p + 1
            r_terms = [(0, constant)] + [
                (p * k, f_core[k]) for k in range(1, degree // p + 1)]
            f_terms = [(0, constant)] + [
                (p * k, r_core[k]) for k in range(1, degree // p + 1)]
            r_poly = sparse_multiply(r_poly, r_terms)
            f_poly = sparse_multiply(f_poly, f_terms)
        for i in range(degree + 1):
            total_r[i] += weight * r_poly[i]
            total_f[i] += weight * f_poly[i]
        rows.append({
            "core": prod(chosen),
            "weight": str(weight),
            "R_numerator": str(weight * r_poly[degree]),
            "F_numerator": str(weight * f_poly[degree]),
        })
    assert total_r[0] == total_f[0] == denominator
    values = {
        "u_n": Fraction(sum(total_r), denominator),
        "u_previous": Fraction(sum(total_r[:-1]), denominator),
        "v_n": Fraction(total_f[degree], denominator),
        "R_n": Fraction(total_r[degree], denominator),
        "squarefree_H_n": Fraction(total_r[degree] + total_f[degree],
                                  2 * denominator),
    }
    assert values["u_n"] - values["u_previous"] == values["R_n"]
    return values, {
        "degree": degree, "cutoff": cutoff, "forced": sorted(forced_all),
        "all_primes": all_primes, "core_count": len(rows),
        "integer_denominator": str(denominator),
        "core_numerators_sha256": hashlib.sha256(
            json.dumps(rows, sort_keys=True).encode()).hexdigest(),
        "values": {k: str(v) for k, v in values.items()},
    }


def main():
    here = Path(__file__).resolve().parent
    packet = here.parent
    certificate_path = packet / "COMPLETED_DEGREE_77_RESULT.json"
    certificate_bytes = certificate_path.read_bytes()
    assert hashlib.sha256(certificate_bytes).hexdigest() == (
        "d52f7faa069b36cece6ead77997c0ba55943147ec567cd68eda686890fb0b9d3")
    expected = json.loads(certificate_bytes)
    values, endpoint = complete_pair(77, 11)
    for name, value in values.items():
        assert value == Fraction(expected["squarefree_coefficients"][name])
    forced7, lower11 = complete_pair(11, 3, {7})
    forced11, lower7 = complete_pair(7, 2, {11})
    forced_both, lower1 = complete_pair(1, 1, {7, 11})
    assert forced7["squarefree_H_n"] == Fraction(-1, 12)
    assert forced11["squarefree_H_n"] == Fraction(1, 18)
    assert forced_both["squarefree_H_n"] == 0
    correction = (forced7["squarefree_H_n"] / 56
                  + forced11["squarefree_H_n"] / 132)
    actual = values["squarefree_H_n"] + correction
    assert correction == Fraction(-71, 66528)
    assert actual == Fraction(expected["full_catalogue_normalized_e_77"])
    assert actual > 0
    result = {
        "verdict": "PASS",
        "scope": "Independent integer arithmetic at degree77 and its required "
                 "conditional lower-degree terms only; no author imports.",
        "author_certificate_sha256": hashlib.sha256(certificate_bytes).hexdigest(),
        "different_core_threshold": 11,
        "endpoint": endpoint,
        "conditional_terms": [lower11, lower7, lower1],
        "prime_power_correction": str(correction),
        "actual_e_77": str(actual),
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    output = here / "ROOT_DEGREE_77_REPLAY.json"
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({
        "verdict": result["verdict"], "degree": 77, "core_count": 32,
        "e_77": str(actual),
        "result_sha256": hashlib.sha256(output.read_bytes()).hexdigest(),
    }))


if __name__ == "__main__":
    main()
