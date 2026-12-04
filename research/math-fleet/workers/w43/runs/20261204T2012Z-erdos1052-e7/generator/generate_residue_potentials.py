"""Generate exact rational supersolutions for prime-path residue potentials.

These data are ordinary arithmetic certificates awaiting a Lean soundness proof.
Starting from alpha=1 and repeatedly applying the monotone Bellman operator
produces a supersolution at every finite iteration. All finite inequalities are
also rechecked here using exact Fractions. No floating-point arithmetic is used.
"""
from fractions import Fraction
from pathlib import Path
import hashlib
import json
import math

BASE = Path(__file__).resolve().parent


def check(modulus, cutoff, alpha):
    checks = 0
    for residue, value in alpha.items():
        assert Fraction(2, cutoff) <= value <= 1
        for multiplier in range(2, cutoff, 2):
            successor = (multiplier * residue - 1) % modulus
            if successor in alpha:
                assert (1 + alpha[successor]) / multiplier <= value
                checks += 1
    return checks


def main():
    exact15 = {1: Fraction(1), 2: Fraction(19, 47), 4: Fraction(38, 47),
               7: Fraction(29, 47), 8: Fraction(1, 2), 11: Fraction(29, 94),
               13: Fraction(11, 47), 14: Fraction(1, 4)}
    tables = {'15': {'modulus': 15, 'small_prime_factors': [3, 5], 'multiplier_cutoff': 10,
                     'iterations': None, 'finite_edge_checks': check(15, 10, exact15),
                     'alpha': {str(r): [v.numerator, v.denominator] for r, v in exact15.items()}}}
    for modulus, factors in ((105, [3, 5, 7]), (165, [3, 5, 11]), (1155, [3, 5, 7, 11])):
        cutoff, iterations = 16, 8
        alpha = {r: Fraction(1) for r in range(modulus) if math.gcd(r, modulus) == 1}
        for _ in range(iterations):
            new = {}
            for r in alpha:
                values = [Fraction(2, cutoff)]
                for multiplier in range(2, cutoff, 2):
                    successor = (multiplier * r - 1) % modulus
                    if successor in alpha:
                        values.append((1 + alpha[successor]) / multiplier)
                new[r] = max(values)
                assert new[r] <= alpha[r]
            alpha = new
        tables[str(modulus)] = {'modulus': modulus, 'small_prime_factors': factors,
                               'multiplier_cutoff': cutoff, 'iterations': iterations,
                               'finite_edge_checks': check(modulus, cutoff, alpha),
                               'alpha': {str(r): [v.numerator, v.denominator] for r, v in alpha.items()}}
    report = {'scope': 'Exact finite rational inequalities; no Lean theorem yet',
              'generator_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'tables': tables}
    output = BASE / 'residue_potentials.json'
    assert not output.exists(), 'Frozen table data already exist; do not overwrite them'
    output.write_text(json.dumps(report, separators=(',', ':')) + '\n')
    print(json.dumps({'path': str(output), 'sha256': hashlib.sha256(output.read_bytes()).hexdigest(),
                      'bytes': output.stat().st_size,
                      'table_sizes': {m: len(t['alpha']) for m, t in tables.items()}}, indent=2))


if __name__ == '__main__':
    main()
