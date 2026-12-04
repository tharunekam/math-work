"""Independently reconstruct admissible witnesses at every exceptional even input."""
import argparse
import json
from math import isqrt
from pathlib import Path


def prime(n):
    if n < 3 or n % 2 == 0:
        return False
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def witnesses(n):
    fib = [0, 1, 1]
    while fib[-1] < n:
        fib.append(fib[-2] + fib[-1])
    out = {'linear-odd': [], 'square-odd': []}
    for t in range(2, len(fib)):
        if fib[t]**2 > n-4:
            break
        for s in range(2,len(fib)):
            p=n-fib[s]-fib[t]**2
            if p < 3:
                break
            if fib[s] % 2 == fib[t] % 2 or not prime(p):
                continue
            out['linear-odd' if fib[s]%2 else 'square-odd'].append([p,s,t])
    return out


def audit(paths):
    results = {}
    for path in paths:
        head, summary = path.read_text().splitlines()[:-1], path.read_text().splitlines()[-1]
        data = dict(x.split('=') for x in summary.split())
        orientation = data['orientation']
        assert int(data['covered']) + int(data['uncovered']) == int(data['even_count'])
        assert len(head) == int(data['uncovered'])
        for line in head:
            kind, value = line.split()
            assert kind == 'UNCOVERED'
            n = int(value)
            assert n % 2 == 0 and int(data['low']) <= n <= int(data['high'])
            ws = witnesses(n)
            assert not ws[orientation]
            other = 'linear-odd' if orientation == 'square-odd' else 'square-odd'
            results[n] = dict(missing=orientation, alternate_count=len(ws[other]),
                              alternate=next(iter(ws[other]), None))
    return results


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('files', nargs='+', type=Path)
    print(json.dumps(audit(p.parse_args().files), sort_keys=True, indent=2))
