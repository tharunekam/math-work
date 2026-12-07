#!/usr/bin/env python3
"""Independently audit A172125 finite-range certificate arithmetic.

Requires python-flint. This is an arithmetic cross-check, not a Lean verifier.
The unchanged official checker must separately accept the exact source bytes.
"""
import argparse
import hashlib
import json
import math
from pathlib import Path
import re

from flint import fmpz


def audit(proof_path: Path, witnesses_path: Path) -> dict:
    raw = proof_path.read_bytes()
    source = raw.decode('utf-8')
    target = 'theorem OMA.solution : OMA.R_oeis_a172125_R1.H1 := by'
    assert source.count(target) == 1, 'wrong or repeated final target'
    assert source.splitlines()[0] == 'import OMAReductions.R_oeis_a172125_R1'
    certificates, solution = source.split(target)
    headers = list(re.finditer(
        r'^private theorem a172125_prime_(\d+) : Nat.Prime (\d+) := by(?: (norm_num|decide))?[ \t]*$',
        certificates, re.MULTILINE))
    verified = set()
    bases = lucas = factor_checks = 0
    for index, header in enumerate(headers):
        p = int(header[1])
        assert p == int(header[2]) and p not in verified, 'prime declaration mismatch'
        end = headers[index + 1].start() if index + 1 < len(headers) else len(certificates)
        body = certificates[header.end():end]
        assert fmpz(p).is_prime(), f'FLINT rejected numeral {p}'
        if header[3]:
            assert p < 10000, 'unexpected large base case'
            bases += 1
        else:
            invocation = re.search(r'apply a172125_lucas (\d+) (\d+) \[([0-9, ]+)\]', body)
            assert invocation and int(invocation[1]) == p, 'wrong Lucas target'
            generator = int(invocation[2])
            factors = [int(q) for q in invocation[3].split(', ')]
            assert math.prod(factors) == p - 1, 'incomplete factorization'
            assert all(q in verified for q in factors), 'forward or missing prime dependency'
            power = re.search(r'change \((\d+) : ZMod (\d+)\) \^ (\d+) = 1', body)
            assert power and tuple(map(int, power.groups())) == (generator, p, p - 1)
            assert pow(generator, p - 1, p) == 1, 'full power identity failed'
            cofactors = re.findall(
                r'· refine ⟨a172125_prime_(\d+), \?_⟩\s+'
                r'change \((\d+) : ZMod (\d+)\) \^ (\d+) ≠ 1', body)
            assert len(cofactors) == len(factors), 'factor condition coverage mismatch'
            for q, condition in zip(factors, cofactors):
                assert tuple(map(int, condition)) == (q, generator, p, (p - 1) // q)
                assert pow(generator, (p - 1) // q, p) != 1, 'factor power identity failed'
            lucas += 1
            factor_checks += len(factors)
        verified.add(p)

    witnesses = json.loads(witnesses_path.read_text())
    assert [row['n'] for row in witnesses] == list(range(1, 101)), 'wrong witness domain'
    branches = re.findall(
        r'· refine ⟨(\d+), by decide, \?_⟩\s+'
        r'rw \[show OMA.S_oeis_a172125.block (\d+) (\d+) - 1 = (\d+) by\s+'
        r'norm_num \[OMA.S_oeis_a172125.block, Finset.prod_range_succ\]\]\s+'
        r'exact a172125_prime_(\d+)', solution)
    assert len(branches) == len(witnesses) == 100, 'wrong final branch count'
    for n_expected, (branch, witness) in enumerate(zip(branches, witnesses), 1):
        k, n, k_again, p, p_again = map(int, branch)
        assert k == k_again == witness['k'] and k >= 1
        assert n == n_expected == witness['n']
        assert p == p_again == int(witness['prime']) and p in verified
        assert math.comb(n + k - 1, k) * math.factorial(k) - 1 == p

    assert (len(headers), bases, lucas, factor_checks) == (236, 116, 120, 514)
    return {
        'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw),
        'privatePrimeLemmas': len(headers), 'baseLemmas': bases,
        'LucasLemmas': lucas, 'primeFactorBranchesChecked': factor_checks,
        'witnessBranches': len(branches), 'rootTarget': 'OMA.R_oeis_a172125_R1.H1',
        'errors': 0,
        'method': 'independent source parse, full integer Lucas identities, backward dependencies, '
                  'case products, and FLINT fmpz_is_prime for each numeral',
        'limitation': 'Arithmetic audit only; Lean compilation and axiom audit are separate gates.'
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('proof', nargs='?', type=Path, default=Path(__file__).with_name('proof.lean'))
    parser.add_argument('--witnesses', type=Path, default=Path(__file__).with_name('witnesses.json'))
    parser.add_argument('--output', type=Path)
    arguments = parser.parse_args()
    report = json.dumps(audit(arguments.proof, arguments.witnesses), indent=2) + '\n'
    if arguments.output:
        arguments.output.write_text(report)
    print(report, end='')
