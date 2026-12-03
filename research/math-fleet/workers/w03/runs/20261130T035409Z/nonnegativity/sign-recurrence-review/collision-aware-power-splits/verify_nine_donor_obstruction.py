#!/usr/bin/env python3
"""One actual source and all nine paired splits; no coefficient scan."""
from collections import Counter
from fractions import Fraction
from math import factorial, gcd, isqrt, prod
import json


def primes(n):
    return [p for p in range(2, n + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def valuation(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def ramanujan_prime_power(p, a, k):
    return sum(p**j * (1 if a-j == 0 else -1 if a-j == 1 else 0)
               for j in range(min(a, valuation(k, p)) + 1))


def moment(parts, degree, squarefree=False):
    result = Fraction(1)
    for p in primes(degree):
        height = 1 if squarefree else valuation(degree, p) + 1
        local = sum((Fraction(prod(ramanujan_prime_power(p, a, k)
                                   for k in parts), p**a)
                     for a in range(height + 1)), start=Fraction(0))
        result *= local / Fraction(p+1, p)
    return result


def z(parts):
    return prod(k**v * factorial(v) for k, v in Counter(parts).items())


def J(p, j):
    return Fraction(p + (-1)**j * (p-1)**j, p+1)


def split(mu, p, b, a):
    nu = list(mu)
    nu.remove(1)
    source = tuple(sorted([p*p] + [p*k for k in nu]))
    m = nu.count(b)
    nu.remove(b)
    donor = tuple(sorted([p*a, p*(p-a), b*a, b*(p-a)]
                         + [p*k for k in nu]))
    correction = (nu.count(a)+1) * (nu.count(p-a)+1)
    ratio = Fraction(p*m, b*a*a*(p-a)**2*correction)
    return source, donor, ratio, correction


def recover(donor, p):
    non_p = [k for k in donor if k % p]
    assert len(non_p) == 2
    b = gcd(*non_p)
    a = min(non_p) // b
    assert sorted(non_p) == [b*a, b*(p-a)] and a < p/2
    rest = list(donor)
    for k in (b*a, b*(p-a), p*a, p*(p-a)):
        rest.remove(k)
    assert all(k % p == 0 for k in rest)
    return tuple(sorted([1, b] + [k//p for k in rest])), b, a


def main():
    p, q, n, mu = 7, 13, 91, (1, 1, 2, 3)
    assert p < q < 2*p and p*q == n and sum(mu) == q-p+1
    source = split(mu, p, 1, 1)[0]
    source_sf_m = moment(source, n, True)
    source_actual_m = moment(source, n)
    sf, actual = source_sf_m/z(source), source_actual_m/z(source)
    assert moment(mu, sum(mu)) == Fraction(1, 12)
    assert z(source) == 100842
    assert sf == Fraction(1303, 9680832)
    assert actual == -Fraction(755, 9680832)
    designated = Fraction(1, 72*64)
    assert actual-sf == -(1-Fraction(1, p*p))*designated
    expected = [Fraction(-35,36), Fraction(49,400), Fraction(-35,288),
                Fraction(-35,144), Fraction(49,400), Fraction(-35,576),
                Fraction(-35,216), Fraction(343,1200), Fraction(-35,432)]
    rows, seen, positive = [], set(), Fraction(0)
    all_donors = Fraction(0)
    for b in (1, 2, 3):
        for a in (1, 2, 3):
            _, donor, denominator_ratio, collision_factor = split(mu,p,b,a)
            assert donor not in seen
            seen.add(donor)
            assert sum(donor) == n and len(donor) == 6 and gcd(*donor) == 1
            assert recover(donor,p) == (mu,b,a)
            m = moment(donor,n)
            assert m == moment(donor,n,True)
            assert Fraction(z(source),z(donor)) == denominator_ratio
            ratio = (m/z(donor))/sf
            assert ratio == expected[len(rows)]
            local_ratio, flips = Fraction(1), []
            for ell in primes(n):
                if ell == p:
                    continue
                j = sum(k % ell == 0 for k in mu)
                eps = int(a*(p-a) % ell == 0)
                jp = j + (1+eps if b % ell == 0 else 2*eps)
                assert jp == sum(k % ell == 0 for k in donor)
                local_ratio *= J(ell,jp)/J(ell,j)
                if ell != 2 and ((j == 1 and eps)
                    or (b % ell == 0 and j >= 2 and not eps)):
                    flips.append(ell)
            assert m/source_sf_m == local_ratio
            assert (ratio > 0) == (len(flips) % 2 == 0)
            weight = m/z(donor)
            if weight > 0:
                positive += weight
            all_donors += weight
            rows.append({'b':b, 'a':a, 'partition':list(donor),
              'moment':str(m), 'weight':str(weight), 'relative_weight':str(ratio),
              'denominator_ratio':str(denominator_ratio),
              'collision_factor':collision_factor, 'sign_flip_primes':flips})
    assert len(seen) == 9
    assert positive/sf == Fraction(637,1200)
    assert actual+positive == -Fraction(75989,11616998400)
    assert sf+positive-designated == -Fraction(127439,11616998400)
    assert actual+all_donors == -Fraction(10565081,46467993600)
    print(json.dumps({'status':'PASS', 'p':p, 'q':q, 'degree':n,
      'mu':list(mu), 'source':list(source), 'source_z':z(source),
      'source_sf_weight':str(sf), 'source_actual_weight':str(actual),
      'designated_marked_loss':str(designated), 'cutoff_primes':primes(n),
      'squared_branches':[7,13], 'donors':rows, 'distinct_donor_count':len(seen),
      'positive_ratio':str(positive/sf),
      'maximal_actual_block':str(actual+positive),
      'maximal_reservoir_minus_loss':str(sf+positive-designated),
      'all_donor_actual_block':str(actual+all_donors),
      'full_coefficient_computed':False, 'complete_cycle_order_computed':False,
      'coefficient_index_scan':False, 'lean_claim':False}, indent=2))


if __name__ == '__main__':
    main()
