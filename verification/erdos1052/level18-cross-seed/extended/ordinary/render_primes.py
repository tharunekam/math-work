"""Render the full Lucas dependency closure for the ordinary route vertices."""
import argparse
import json
from math import isqrt
from pathlib import Path


def certify_small(prime):
    predecessor = prime - 1
    factors = []
    for divisor in range(2, isqrt(predecessor) + 2):
        exponent = 0
        while predecessor % divisor == 0:
            exponent += 1
            predecessor //= divisor
        if exponent:
            factors.append((divisor, exponent))
    if predecessor > 1:
        factors.append((predecessor, 1))
    generator = next(
        candidate for candidate in range(2, prime)
        if all(pow(candidate, (prime-1)//factor, prime) != 1 for factor, _ in factors)
    )
    return {'generator': generator, 'factors': factors}


def source(table, stage):
    data = json.loads(table.read_text())
    certificates = {int(prime): row for prime, row in data['lucas'].items()}
    vertices = {row['r'] for row in data['rows']}
    for row in data['rows']:
        for route in row['paths']:
            vertices.update(route)

    closure = set()
    def include(prime):
        if prime in closure:
            return
        closure.add(prime)
        if prime == 2:
            return
        if prime not in certificates:
            if prime >= 1000:
                raise ValueError(f'Missing published Lucas certificate for {prime}')
            certificates[prime] = certify_small(prime)
        for factor, _ in certificates[prime]['factors']:
            include(factor)

    for vertex in vertices:
        include(vertex)
    primes = sorted(closure)
    if (len(vertices), len(primes), len(data['lucas'])) != (462, 833, 687):
        raise ValueError('The certificate counts differ from the bound level-18 data')
    last = (len(primes)-1)//48
    for index in range(last+1):
        previous = 'PartitionTailCertificate' if index == 0 else f'Extended53PrimeFacts{index-1}'
        lines = [
            f'import {previous}', '',
            '/-! Lucas certificates for the prime divisors used by the level-18 routes. -/',
            'namespace Extended53PrimeFacts', 'open PartitionPrimeCertificate PartitionTailCertificate',
            'set_option maxRecDepth 16000', 'set_option maxHeartbeats 0', '',
        ]
        for prime in primes[48*index:48*(index+1)]:
            if prime == 2:
                lines.append('theorem prime2 : ByDivisors 2 := coreLucas.two')
                continue
            row = certificates[prime]
            known = 'empty'
            for factor, _ in reversed(row['factors']):
                known = f'(cons prime{factor} {known})'
            entries = ', '.join(f'({p}, {e})' for p, e in row['factors'])
            lines.extend([
                f'theorem prime{prime} : ByDivisors {prime} :=',
                f'  scalar {prime} {row["generator"]} [{entries}]', f'    {known} rfl', '',
            ])
        lines.extend(['end Extended53PrimeFacts', ''])
        (stage/f'Extended53PrimeFacts{index}.lean').write_text('\n'.join(lines))
    return last


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('table', type=Path)
    parser.add_argument('directory', type=Path)
    args = parser.parse_args()
    source(args.table, args.directory)
