"""Audit one Gaussian Fermat–Catalan witness, or replay the published inventory.

A candidate is a JSON object with three integer coordinate pairs under "bases"
and three positive integer "exponents", in the order X^p + Y^q = Z^r. Results
give exact Bézout witnesses and compare only with the accompanying inventory.
"""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path


@dataclass(frozen=True, order=True)
class Gaussian:
    re: int
    im: int

    def __add__(self, other):
        return Gaussian(self.re + other.re, self.im + other.im)

    def __neg__(self):
        return Gaussian(-self.re, -self.im)

    def __sub__(self, other):
        return self + -other

    def __mul__(self, other):
        return Gaussian(self.re * other.re - self.im * other.im,
                        self.re * other.im + self.im * other.re)

    def __pow__(self, exponent):
        result, factor = ONE, self
        while exponent:
            if exponent % 2:
                result = result * factor
            factor = factor * factor
            exponent //= 2
        return result

    def conjugate(self):
        return Gaussian(self.re, -self.im)

    def norm(self):
        return self.re * self.re + self.im * self.im

    def coordinates(self):
        return [self.re, self.im]


ZERO = Gaussian(0, 0)
ONE = Gaussian(1, 0)
I = Gaussian(0, 1)


def bezout(x, y):
    a, b = x, y
    s, t = ONE, ZERO
    u, v = ZERO, ONE
    while b != ZERO:
        numerator = a * b.conjugate()
        denominator = b.norm()
        nearest = lambda n: (2 * n + denominator) // (2 * denominator)
        q = Gaussian(nearest(numerator.re), nearest(numerator.im))
        a, b = b, a - q * b
        s, t, u, v = u, v, s - q * u, t - q * v
        assert b.norm() < a.norm()
    if a.norm() == 1:
        s, t = a.conjugate() * s, a.conjugate() * t
        a = ONE
    assert s * x + t * y == a
    return a, s, t


def canonical_signed_terms(terms):
    """Apply common units, complex conjugation and permutations to A+B-C=0."""
    a, b, c = terms
    signed = (a, b, -c)
    options = []
    for triple in (signed, tuple(z.conjugate() for z in signed)):
        for unit in (ONE, I, -ONE, -I):
            options.append(tuple(sorted(unit * z for z in triple)))
    return min(options)


def data(case):
    bases = case['bases']
    powers = case['exponents']
    if not (len(bases) == len(powers) == 3):
        raise ValueError('expected three bases and three exponents')
    for pair in bases:
        if len(pair) != 2 or any(type(n) is not int for n in pair):
            raise ValueError('Gaussian coordinates must be integer pairs')
    if any(type(n) is not int or n < 2 for n in powers):
        raise ValueError('exponents must be integers at least two')
    bases = tuple(Gaussian(*z) for z in bases)
    terms = tuple(z**n for z,n in zip(bases, powers))
    return bases, powers, terms


def audit(case, inventory):
    bases, (p,q,r), terms = data(case)
    if terms[0] + terms[1] != terms[2]:
        raise ValueError('power sum fails')
    if not all(z.norm() > 1 for z in bases):
        raise ValueError('zero or unit base')
    if p*q + p*r + q*r >= p*q*r:
        raise ValueError('exponent reciprocal sum is not strictly below one')
    pairs = ((0,1), (0,2), (1,2))
    certificates = []
    for i,j in pairs:
        gcd, s, t = bezout(bases[i], bases[j])
        if gcd != ONE:
            raise ValueError(f'bases {i}, {j} have nonunit gcd {gcd}')
        certificates.append(dict(indices=[i,j],s=s.coordinates(),t=t.coordinates()))
    normal = canonical_signed_terms(terms)
    norms = sorted(z.norm() for z in terms)
    by_orbit, by_norm = [], []
    for known in inventory:
        if [int(s) for s in known['sorted_powered_term_norms']] == norms:
            by_norm.append(known['id'])
        if canonical_signed_terms(data(known)[2]) == normal:
            by_orbit.append(known['id'])
    return dict(terms=[z.coordinates() for z in terms],bezout=certificates,
                sorted_powered_term_norms=list(map(str,norms)),
                published_norm_matches=by_norm,published_signed_term_matches=by_orbit)


def main():
    parse = argparse.ArgumentParser(description=__doc__)
    parse.add_argument('candidate',nargs='?',type=Path)
    args = parse.parse_args()
    inventory = json.loads(Path(__file__).with_name('known-identities.json').read_text())['identities']
    if args.candidate:
        print(json.dumps(audit(json.loads(args.candidate.read_text()),inventory),indent=2))
    else:
        for known in inventory:
            result = audit(known,inventory)
            assert result['published_norm_matches'] == result['published_signed_term_matches'] == [known['id']]
        print(f'All {len(inventory)} published identities passed; fingerprints are distinct.')


if __name__ == '__main__':
    main()
