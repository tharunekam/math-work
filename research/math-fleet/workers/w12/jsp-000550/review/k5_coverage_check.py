#!/usr/bin/env python3
"""Exact computational component of a bounded-denominator k=5 exclusion.

The mathematical reduction uses c/K5_APPROXIMATION.md and Worley (1981),
Theorem 1. This is NOT a proof of the unrestricted Erdos 677 conjecture,
and it is NOT a Lean kernel checker. No floating-point arithmetic is used.

This independently isolates each fifth root, obtains its common CF prefix,
checks the final-four denominator guard, enumerates the finite Worley
neighbor set, and solves the exact integral-scale quadratic in every
included direction. It also checks any resulting witness against the
original statement with the independent Euclidean-LCM validator.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from datetime import datetime, timezone
from fractions import Fraction
from math import comb, gcd, isqrt
from pathlib import Path

from validate677 import validate_record


RATIOS = ((1,2),(1,3),(1,4),(1,6),(1,12),(2,3),(3,4))
PAIRS = ((1,1),(1,2),(1,3),(2,1),(3,1))


def root_enclosure(a, b, digits):
    scale = 10**digits
    # 1 < (b/a)^(1/5) < 2 for all seven pairs.
    lo, hi = scale, 2*scale
    while hi-lo > 1:
        middle = (lo+hi)//2
        if a*middle**5 <= b*scale**5:
            lo = middle
        else:
            hi = middle
    assert a*lo**5 < b*scale**5 < a*hi**5
    assert hi == lo+1
    return Fraction(lo,scale), Fraction(hi,scale)


def rational_cf(value):
    numerator, denominator = value.numerator, value.denominator
    result = []
    while denominator:
        integer, residue = divmod(numerator,denominator)
        result.append(integer)
        numerator, denominator = denominator, residue
    return result


def prefix_for_interval(lo,hi):
    result = []
    for left, right in zip(rational_cf(lo),rational_cf(hi)):
        if left != right:
            break
        result.append(left)
    return result


def convergents(prefix):
    prevprev, prev = (0,1),(1,0)
    result = []
    for term in prefix:
        current = (term*prev[0]+prevprev[0],term*prev[1]+prevprev[1])
        assert abs(current[0]*prev[1]-prev[0]*current[1]) == 1
        result.append((current,prev))
        prevprev,prev = prev,current
    return result


def necessary_directions(convs,bound):
    result = set()
    for (P,Q),(R,S) in convs:
        candidates = [(P,Q)]
        for u,v in PAIRS:
            for sign in (-1,1):
                pp,qq = u*P+sign*v*R,u*Q+sign*v*S
                if qq < 0:
                    pp,qq = -pp,-qq
                if qq:
                    assert gcd(pp,qq) == 1
                candidates.append((pp,qq))
        for pp,qq in candidates:
            if 0 < qq <= bound and pp > qq:
                assert gcd(pp,qq) == 1
                result.add((pp,qq))
    return result


def all_scales(a,b,p,q):
    A = a*p**5-b*q**5
    B = -5*(a*p**3-b*q**3)
    C = 4*(a*p-b*q)
    assert A != 0  # none of the seven ratios is a rational fifth power
    D = B*B-4*A*C
    if D < 0:
        return []
    root = isqrt(D)
    if root*root != D:
        return []
    scales = set()
    for numerator in (-B-root,-B+root):
        z,remainder = divmod(numerator,2*A)
        if remainder == 0 and z > 0:
            d = isqrt(z)
            if d*d == z:
                scales.add(d)
    return sorted(scales)


def fifth_product(t):
    value = 1
    for offset in (-2,-1,0,1,2):
        value *= t+offset
    return value


def check_positive_identity():
    # Polynomial coefficients in z for the analytic bound, independently
    # expanded with Fraction and the binomial theorem.
    left = [Fraction(1),Fraction(-5),Fraction(4),Fraction(0),Fraction(0),Fraction(0)]
    for i in range(6):
        left[i] -= Fraction(comb(5,i))*Fraction(-6,5)**i
    right = [Fraction(0) for _ in range(6)]
    for power,weight in ((4,32),(3,1072),(2,14592),(1,64972),(0,3707)):
        for i in range(power+1):
            right[i+1] += Fraction(weight*comb(power,i)*(-9)**i,84375)
    assert left == right
    return [str(coefficient) for coefficient in left]


def run(bound,digits):
    identity = check_positive_identity()
    result = dict(
        problem="JSP-000550 / Erdos 677", length=5,
        exact_scope=f"No equal-length disjoint LCM collision with (n+3)/gcd(n+3,m+3) <= {bound}, conditional on the stated mathematical reduction and published Worley theorem.",
        reduced_denominator_bound=str(bound), root_digits=digits,
        complete_conjecture_proof=False, lean_kernel_certificate=False,
        mathematical_argument="../c/K5_APPROXIMATION.md",
        external_theorem="Worley (1981), Theorem 1, approximation constant 2",
        external_theorem_doi="https://doi.org/10.1017/S1446788700033486",
        checked_at=datetime.now(timezone.utc).isoformat(),
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        analytic_identity_coefficients=identity, ratios=[], counterexamples=[],
    )
    for a,b in RATIOS:
        lo,hi = root_enclosure(a,b,digits)
        prefix = prefix_for_interval(lo,hi)
        convs = convergents(prefix)
        assert len(convs) >= 4
        last_four = [current[1] for current,previous in convs[-4:]]
        assert all(Q>bound for Q in last_four), "Insufficient CF prefix to close the signed-combination tail"
        directions = sorted(necessary_directions(convs,bound))
        below_root = 0
        positive_scales = []
        disjoint_product_solutions = []
        for p,q in directions:
            if a*p**5 >= b*q**5:
                continue
            below_root += 1
            for d in all_scales(a,b,p,q):
                assert a*fifth_product(d*p) == b*fifth_product(d*q)
                n,m = d*q-3,d*p-3
                record = dict(a=a,b=b,p=str(p),q=str(q),d=str(d),n=str(n),m=str(m),k=5)
                positive_scales.append(record)
                if n >= 0 and m >= n+5:
                    checked = validate_record(record,trace=True)
                    disjoint_product_solutions.append(checked)
                    if checked["valid_counterexample"]:
                        result["counterexamples"].append(checked)
        result["ratios"].append(dict(
            a=a,b=b,
            lower_numerator=str(lo.numerator),lower_denominator=str(lo.denominator),
            upper_numerator=str(hi.numerator),upper_denominator=str(hi.denominator),
            common_cf_prefix=prefix, final_four_denominators=[str(Q) for Q in last_four],
            final_four_exceed_bound=True,
            necessary_directions=len(directions), directions_below_root=below_root,
            positive_scales=positive_scales,
            disjoint_product_solutions=disjoint_product_solutions,
        ))
    result["all_assertions_passed"] = True
    result["no_disjoint_product_solutions_in_covered_directions"] = not any(
        row["disjoint_product_solutions"] for row in result["ratios"])
    result["bounded_exclusion_holds"] = not result["counterexamples"]
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--denominator-digits",type=int,default=60)
    parser.add_argument("--root-digits",type=int,default=150)
    parser.add_argument("--out",type=Path,required=True)
    args=parser.parse_args()
    assert args.denominator_digits >= 0 and args.root_digits > 0
    result=run(10**args.denominator_digits,args.root_digits)
    args.out.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({"all_assertions_passed":result["all_assertions_passed"],
                      "complete_conjecture_proof":False,
                      "bounded_exclusion_holds":result["bounded_exclusion_holds"],
                      "bound":result["reduced_denominator_bound"],
                      "directions":sum(row["necessary_directions"] for row in result["ratios"]),
                      "positive_scales":sum(len(row["positive_scales"]) for row in result["ratios"]),
                      "disjoint_product_solutions":sum(len(row["disjoint_product_solutions"]) for row in result["ratios"])},indent=2))


if __name__=="__main__":
    main()
