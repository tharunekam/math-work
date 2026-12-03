#!/usr/bin/env python3
"""One structural stress case: full degree 106 and its required degree-53 base.

No search or fourth-order re-enumeration.  All arithmetic is exact.  The
frozen degree-77 engine is read unchanged and its source hash is enforced.
"""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path
from math import prod
import hashlib
import importlib.util
import json
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ENGINE = HERE.parent / 'diagonal-uv-balance' / 'verify_completed_degree_77.py'
ENGINE_SHA = '1ab5362bf3728cd244adb8973562b6b17a8b0e5e671bf612480477f7ce5f39a5'
assert hashlib.sha256(ENGINE.read_bytes()).hexdigest() == ENGINE_SHA
spec = importlib.util.spec_from_file_location('frozen_degree_complete_engine', ENGINE)
engine = importlib.util.module_from_spec(spec)
spec.loader.exec_module(engine)


def input_root():
    # The two explicit same-project layouts: canonical run/nonnegativity,
    # and the current scratch research layout. No other directory is probed.
    canonical = HERE.parents[1]
    if (canonical / 'w10-counterexample-106-input.json').is_file():
        return canonical
    return canonical / 'nonnegativity-research'


def checked_json(path, expected_sha):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == expected_sha
    return json.loads(raw)


def qvalue(pair):
    return Fraction(pair['numerator'], pair['denominator'])


def h_value(degree, cutoff, forced=()):
    r, v, _ = engine.completed_pair(degree, cutoff, forced)
    return (r[degree] + v[degree]) / 2


def odd_squarefree_mean(degree, cutoff):
    """Compute directly with prime 2 omitted, including the odd normalizer.

    This is separate averaging code, using the same frozen exact integer
    Euler factors.  It checks the dyadic conversion before power additions.
    """
    ps = [p for p in engine.primes(degree) if p != 2]
    small = [p for p in ps if p <= cutoff]
    large = [p for p in ps if p > cutoff]
    assert all(p * q > degree for i, p in enumerate(large) for q in large[i+1:])
    total = 0
    for chosen in engine.subsets(small):
        weight = prod(p for p in small if p not in chosen)
        r = engine.factor_product(chosen, degree)
        v = engine.factor_product(chosen, degree, inverse=True)
        tr, tv = r[:], v[:]
        for p in large:
            fr = {p*j: v[j] for j in range(degree // p + 1)}
            fv = {p*j: r[j] for j in range(degree // p + 1)}
            fr[0] += p
            fv[0] += p
            tr = engine.sparse_product(tr, fr)
            tv = engine.sparse_product(tv, fv)
        total += weight * (tr[degree] + tv[degree])
    return Fraction(total, 2 * prod(p + 1 for p in ps))


def normalizer(degree):
    ps = engine.primes(degree)
    primorial = prod(ps)
    integer_denominator = prod(p + 1 for p in ps)
    return {'primes': ps, 'primorial': str(primorial),
            'M_n': str(degree * primorial),
            'D_n': str(Fraction(integer_denominator, primorial)),
            'odd_D_n': str(Fraction(integer_denominator, primorial) / Fraction(3, 2)),
            'product_p_plus_one': str(integer_denominator),
            'catalogue_scale_n_product_p_plus_one': str(degree * integer_denominator)}


def main():
    root = input_root()
    w10_sha = 'c0027a6f8c40b34f2b08e53e91c0f8d25786bf46206b7e29f4764059ba2fafe9'
    review_sha = '8368b7b62e074f096ab9a4673e7f3e8abd6e04c13852f255c1c32f9be05fd349'
    w10 = checked_json(root / 'w10-counterexample-106-input.json', w10_sha)
    review = checked_json(root / 'independent_review' / 'COMPLETE_FOURTH_106_REVIEW.json', review_sha)
    q4 = qvalue(w10['exact_E4'])
    assert q4 == qvalue(review['exact_fourth_order_component']) < 0
    assert w10['n'] == review['n'] == 106
    assert w10['partition_count'] == review['partition_count'] == 8505

    h106 = h_value(106, 10)
    assert h106 == h_value(106, 13)
    h53 = h_value(53, 7)
    assert h53 == h_value(53, 11)
    assert h_value(1, 1, (53,)) == 0
    e53 = h53

    # Every divisor of 106 is included in the simultaneous power formula.
    terms = []
    for a, lower, forced, cutoff in [(1,106,(),10), (2,53,(2,),7),
                                     (53,2,(53,),1), (106,1,(2,53),1)]:
        conditional = h106 if a == 1 else h_value(lower, cutoff, forced)
        prefactor = Fraction(1, a * prod(p+1 for p in forced))
        terms.append({'dilation':a, 'degree':lower, 'forced_primes':list(forced),
                      'conditional_H':str(conditional), 'prefactor':str(prefactor),
                      'contribution':str(prefactor * conditional)})
    assert Fraction(terms[1]['conditional_H']) == -3*e53
    assert Fraction(terms[2]['conditional_H']) == Fraction(1,2)
    assert Fraction(terms[3]['conditional_H']) == 0
    e106 = sum(Fraction(term['contribution']) for term in terms)
    assert e106 == h106 - e53/2 + Fraction(1,5724)

    odd53 = odd_squarefree_mean(53, 7)
    odd106 = odd_squarefree_mean(106, 10)
    assert odd53 == 3*h53 and odd106 == h106
    # O_53 and O_106 each have one additional power of 53.
    # Its lower degree is respectively 1 (zero) and 2 (one half).
    a53 = odd53
    a106 = odd106 + Fraction(1,5724)
    quarter = a106 - a53/4
    assert a53 == 3*e53
    assert a106 == e106 + e53/2
    assert quarter == e106 - e53/4
    assert e53 > 0 and e106 > 0 and quarter > 0

    remainder = e106 - q4
    assert remainder > -q4 > 0
    norms = {'53':normalizer(53), '106':normalizer(106)}
    b53 = e53 * int(norms['53']['catalogue_scale_n_product_p_plus_one'])
    b106 = e106 * int(norms['106']['catalogue_scale_n_product_p_plus_one'])
    assert b53.denominator == b106.denominator == 1

    print(json.dumps({
      'status':'PASS', 'scope':'Only predetermined index 106 and required degree-53 base',
      'engine_sha256':ENGINE_SHA,
      'known_Q4_input_sha256':w10_sha, 'known_Q4_review_sha256':review_sha,
      'source_commit':review['source_commit'], 'source_path':review['source_path'],
      'normalizers':norms,
      'cutoff_cross_checks':{'106':[10,13], '53':[7,11]},
      'squarefree_H_106':str(h106), 'squarefree_H_53':str(h53),
      'full_e_53':str(e53), 'full_e_106':str(e106),
      'degree_106_prime_power_terms':terms,
      'degree_106_prime_power_correction':str(e106-h106),
      'odd_squarefree_H_53':str(odd53), 'odd_squarefree_H_106':str(odd106),
      'full_odd_A_53':str(a53), 'full_odd_A_106':str(a106),
      'actual_quarter_defect_A106_minus_A53_over4':str(quarter),
      'known_complete_Q4_106':str(q4),
      'complete_cross_order_remainder_e106_minus_Q4_106':str(remainder),
      'catalogue_b_53':str(b53.numerator), 'catalogue_b_106':str(b106.numerator),
      'Q4_partition_reenumeration':False, 'broader_degree_scan':False,
      'universal_nonnegativity_claim':False, 'lean_claim':False}, indent=2))


if __name__ == '__main__':
    main()
