#!/usr/bin/env python3
"""Fixed positive auxiliary constant plus four actual partitions of 77.

There is no catalogue coefficient scan or adaptive choice of A.  A=1024
was declared before this computation.  Its sum contains only positive
arithmetic weights; it supplies a uniform analytic donor bound.
"""
from fractions import Fraction
from collections import Counter
from math import prod, gcd, factorial
from pathlib import Path
import hashlib
import json

A = 1024
GRID = 1_000_000


def factor(n):
    out = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def divisors(n):
    ds = [1]
    for p, v in factor(n).items():
        ds = [a * p**j for a in ds for j in range(v+1)]
    return sorted(ds)


def mu(n):
    fs = factor(n)
    return 0 if any(v > 1 for v in fs.values()) else (-1)**len(fs)


def ramanujan(d, k):
    return sum(a * mu(d // a) for a in divisors(gcd(d, k)))


def K(n):
    return prod((Fraction(p*p-p+1, p+1) for p in factor(n) if p != 2),
                start=Fraction(1))


def cycle_denominator(parts):
    return prod(k**m * factorial(m) for k, m in Counter(parts).items())


def literal_partition_weight(parts, modulus):
    normalizer = prod((Fraction(p+1, p) for p in factor(modulus)),
                      start=Fraction(1))
    moment = sum((Fraction(prod(ramanujan(d, k) for k in parts), d)
                  for d in divisors(modulus)), start=Fraction(0)) / normalizer
    return moment / cycle_denominator(parts)


def auxiliary_constant():
    direct = [Fraction(0)] + [K(a) for a in range(1, A+1)]
    # Independent divisor-convolution identity K(m)=sum_(d|m)c(d), with
    # c(p)=K(p)-1=p(p-2)/(p+1), c supported on odd squarefree d.
    convolved = [Fraction(0)] * (A+1)
    for d in range(1, A+1):
        fs = factor(d)
        if 2 in fs or any(v > 1 for v in fs.values()):
            continue
        c = prod((Fraction(p*(p-2), p+1) for p in fs), start=Fraction(1))
        for m in range(d, A+1, d):
            convolved[m] += c
    assert direct == convolved
    t = Fraction(1,8) + sum((direct[a] / (a*a) for a in range(3,A+1)),
                            start=Fraction(0))
    lower_integer = sum((GRID*direct[a]/(a*a)).numerator //
                        (GRID*direct[a]/(a*a)).denominator for a in range(3,A+1))
    lower = Fraction(1,8) + Fraction(lower_integer, GRID)
    assert t >= lower > 2
    return {'A':A, 'positive_term_count':A-2, 'floor_grid':GRID,
            'floor_sum_integer':lower_integer, 'rigorous_lower_bound':str(lower),
            'direct_and_divisor_convolution_match':True,
            'exact_T_sha256':hashlib.sha256(str(t).encode()).hexdigest(),
            'result':'T_1024 > 2', 'sufficient_prime_threshold':2*A+1}


def actual_partition_block():
    p, q = 7, 11
    r = q-p
    source = tuple(sorted([p*p, 2*p] + [p]*(r-2)))
    # All parts in this predeclared block have prime support {2,3,5,7}.
    # Other required cutoff primes normalize away; the extra 11^2 branch
    # vanishes because not every part is divisible by 11.
    sf_modulus = 2*3*5*7
    actual_reduced_modulus = 2*3*5*7**2
    sf_source = literal_partition_weight(source, sf_modulus)
    full_source = literal_partition_weight(source, actual_reduced_modulus)
    assert sf_source == Fraction(1303,1613472)
    assert full_source == -Fraction(755,1613472)
    assert full_source-sf_source == -Fraction(1,784)
    donors = []
    seen = set()
    for a in range(1,(p-1)//2+1):
        parts = tuple(sorted([p*a,p*(p-a),a,p-a,2*p] + [p]*(r-3)))
        assert sum(parts) == p*q and len(parts) == r+2
        assert gcd(*parts) == 1 and parts not in seen and parts != source
        seen.add(parts)
        c = r-2 if a == 1 else 2 if a == 2 else 1
        ratio = Fraction(p*(r-2),a*a*(p-a)**2*c) * K(a*(p-a))
        full_weight = literal_partition_weight(parts, actual_reduced_modulus)
        squarefree_weight = literal_partition_weight(parts, sf_modulus)
        assert full_weight == squarefree_weight == sf_source*ratio > 0
        donors.append({'a':a,'partition':list(parts),'multiplicity_factor':c,
                       'ratio_to_squarefree_source':str(ratio),
                       'actual_and_squarefree_weight':str(full_weight)})
    donor_total = sum(Fraction(d['actual_and_squarefree_weight']) for d in donors)
    marked_component = Fraction(1,6*factorial(r-2))
    explicit_marked_loss = marked_component / (p+1)**2
    actual_block = full_source + donor_total
    stronger_payment = sf_source + donor_total - explicit_marked_loss
    assert sum(Fraction(d['ratio_to_squarefree_source']) for d in donors) == Fraction(1813,2400)
    assert actual_block == Fraction(550339,3872332800) > 0
    assert stronger_payment == Fraction(447439,3872332800) > 0
    return {'p':p,'q':q,'degree':p*q,'r':r,'source_partition':list(source),
            'squarefree_source_weight':str(sf_source),'actual_source_weight':str(full_source),
            'source_power_correction':str(full_source-sf_source),'donors':donors,
            'marked_W_r_rplus1':str(marked_component),
            'explicit_marked_loss_W_over_pplus1_squared':str(explicit_marked_loss),
            'actual_source_plus_donors':str(actual_block),
            'squarefree_source_plus_donors_minus_explicit_marked_loss':str(stronger_payment),
            'literal_reduced_moduli':[sf_modulus,actual_reduced_modulus],
            'whole_coefficient_computed':False}


def main():
    prior = Path(__file__).resolve().parent.parent / 'diagonal-uv-balance' / 'COMPLETED_DEGREE_77_RESULT.json'
    raw = prior.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == 'd52f7faa069b36cece6ead77997c0ba55943147ec567cd68eda686890fb0b9d3'
    conditional = json.loads(raw)['prime_power_terms'][0]['conditional_H']
    assert Fraction(conditional) == -Fraction(1,12)
    print(json.dumps({'status':'PASS','auxiliary_constant':auxiliary_constant(),
      'actual_predeclared_partition_block':actual_partition_block(),
      'negative_dilation_family':{'degree':'11*7^k','dilation':'7^k','domain':'integer k>=1',
        'exact_single_dilation_summand':'-1/(96*7^k)','input_conditional_H':conditional,
        'total_correction_sign_asserted':False,'full_coefficient_sign_asserted':False},
      'scope':'One positive arithmetic constant and one four-partition block at existing degree77',
      'coefficient_range_scan':False,'adaptive_constant_cutoff':False,
      'universal_coefficient_sign_claim':False,'lean_claim':False},indent=2))


if __name__ == '__main__':
    main()
