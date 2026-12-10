#!/usr/bin/env python3
"""Small independent arithmetic/source audit; this is not a Lean kernel receipt."""

import argparse
import ast
import hashlib
import itertools
import json
import math
from pathlib import Path
import re
import time


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    started = time.monotonic()
    base = Path(__file__).resolve().parent
    provenance = json.loads((base / 'provenance.json').read_text())
    recovered = []
    for record in provenance['files']:
        data = (base / record['path']).read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        blob = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
        assert digest == record['expected_sha256']
        assert blob == record['git_blob']
        recovered.append(dict(path=record['path'], bytes=len(data), sha256=digest, git_blob=blob))

    level = next((base / 'proofs').glob('*R1.H2.R1.H1*')).read_text()
    certs = {}
    for p, g, fuel, factors in re.findall(
            r'\n\s+prime_of_lucas (\d+) (\d+) (\d+) (\[[^\n]+\])', level):
        p, g, fuel = map(int, (p, g, fuel))
        assert p not in certs
        certs[p] = (g, fuel, ast.literal_eval(factors))
    assert len(certs) > 50
    checked = set()
    base_primes = set()
    pending = set()

    def prime(p):
        if p in checked:
            return
        assert p not in pending, ('cyclic certificate', p)
        pending.add(p)
        if p in certs:
            g, fuel, factors = certs[p]
            assert p >= 2 and p < 16 ** fuel
            assert p - 1 == math.prod(q ** e for q, e in factors)
            assert pow(g, p - 1, p) == 1
            for q, e in factors:
                assert e >= 1
                prime(q)
                assert pow(g, (p - 1) // q, p) != 1
        else:
            # Every leaf is small; exact trial division, without a probable-prime oracle.
            assert 2 <= p < 1000, ('unexpected large unproved leaf', p)
            assert all(p % d for d in range(2, math.isqrt(p) + 1))
            base_primes.add(p)
        pending.remove(p)
        checked.add(p)

    for p in certs:
        prime(p)
    vertices = ast.literal_eval(re.search(
        r'private def vertices : List ℕ :=\s*(\[[^\n]+\])', level).group(1))
    for p in vertices:
        prime(p)
        assert p not in (2, 53)
    divisors = ast.literal_eval(re.search(
        r'private def forbiddenDivisors : List ℕ :=\s*(\[[^\n]+\])', level).group(1))
    assert len(divisors) == 23 and len(set(divisors)) == 23
    exclusions = level.split('private theorem exclusions', 1)[1].split('/-- A prime', 1)[0]
    rows = re.findall(r'(?ms)^  · apply (square_path|meeting_paths)(.*?)(?=^  · apply|\Z)', exclusions)
    assert len(rows) == len(divisors)
    row_receipts = []
    seed_count = 0

    def path_ok(start, finish, route):
        assert start in vertices
        for successor in route:
            assert successor in vertices and (start + 1) % successor == 0
            start = successor
        assert start == finish

    for d, (kind, row) in zip(divisors, rows):
        params = {name: int(value) for name, value in re.findall(r'\(([qzpsr]) := (\d+)\)', row)}
        routes = [ast.literal_eval(x) for x in re.findall(r'\[[0-9, ]*\]', row)]
        seeds = [tuple(map(int, values)) for values in re.findall(
            r'dvd_pow_add_one_of_powMod 53 \(262144 \* (\d+)\) (\d+) (\d+)', row)]
        for sd, q, fuel in seeds:
            assert sd == d and 262144 * d < 16 ** fuel
            assert pow(53, 262144 * d, q) == q - 1
        seed_count += len(seeds)
        assert params['r'] in vertices
        path_ok(params['q'], params['p'], routes[0])
        if kind == 'square_path':
            assert len(routes) == len(seeds) == 1
            assert seeds[0][1] == params['q']
            assert (params['p'] + 1) % (params['r'] ** 2) == 0
        else:
            assert len(routes) == len(seeds) == 2
            assert [x[1] for x in seeds] == [params['q'], params['z']]
            path_ok(params['z'], params['s'], routes[1])
            assert params['p'] != params['s']
            assert (params['p'] + 1) % params['r'] == 0
            assert (params['s'] + 1) % params['r'] == 0
        row_receipts.append(dict(d=d, method=kind, parameters=params, routes=routes))

    # Independent finite comparator: enumerate unordered prime subsets, solve their
    # balance for C exactly, and compare to the recursive catalogue. The proof of
    # the universal p < B bound is reviewed separately in mathematical-review.md.
    small_primes = [p for p in range(3, 64) if all(p % q for q in range(2, math.isqrt(p) + 1))]

    def catalog(slots, B, lower):
        result = {(B, ())}
        if slots:
            for p in small_primes:
                if lower <= p < B and B % (p + 1) == 0:
                    result.update((C, (p,) + ps) for C, ps in catalog(slots - 1, B // (p + 1) * p, p + 1))
        return result

    comparisons = 0
    accepted_pairs = 0
    for B in range(1, 65):
        for lower in (3, 4, 7):
            candidates = [p for p in small_primes if lower <= p < B]
            for slots in range(4):
                expected = set()
                for size in range(slots + 1):
                    for ps in itertools.combinations(candidates, size):
                        numerator = B * math.prod(ps)
                        denominator = math.prod(p + 1 for p in ps)
                        C, remainder = divmod(numerator, denominator)
                        if remainder == 0:
                            expected.add((C, ps))
                actual = catalog(slots, B, lower)
                assert actual == expected, (B, lower, slots, actual ^ expected)
                assert (B, ()) in actual
                comparisons += 1
                accepted_pairs += len(actual)

    report = dict(
        status='passed independent arithmetic and source audit; Lean check separate',
        files=recovered,
        level18=dict(lucas_certificates=len(certs), exact_trial_division_leaves=sorted(base_primes),
                     vertices=len(vertices), exclusion_rows=len(rows), modular_seeds=seed_count,
                     row_receipts=row_receipts),
        catalogue_comparator=dict(B_interval=[1, 64], lower_values=[3, 4, 7], slots_interval=[0, 3],
                                  comparisons=comparisons, cumulative_accepted_pairs=accepted_pairs),
        seconds=round(time.monotonic() - started, 6),
        limits='Arithmetic audit and bounded comparison are not universal Lean verification. '
               'No current stock, hosted, signed-queue or upstream acceptance is asserted.')
    output = json.dumps(report, indent=2) + '\n'
    if args.out:
        args.out.write_text(output)
    print(json.dumps({key: value for key, value in report.items() if key not in ('files', 'level18')}, indent=2))
    print(json.dumps({key: value for key, value in report['level18'].items() if key != 'row_receipts'}, indent=2))


if __name__ == '__main__':
    main()
