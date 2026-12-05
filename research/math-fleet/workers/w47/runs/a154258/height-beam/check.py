"""Independently enumerate all admissible residuals at each reported minimum."""
import json
import sys
from pathlib import Path
from sympy import isprime


def witnesses(n):
    fib = [0, 1]
    while fib[-1] < n:
        fib.append(fib[-1] + fib[-2])
    result = {}
    for s, a in enumerate(fib[2:], 2):
        for t, b in enumerate(fib[2:], 2):
            p = n - a - b*b
            if p < 3:
                break
            if (a % 2 or b % 2) and p % 2 and isprime(p):
                result.setdefault(p, [p, s, t])
    return sorted(result.values())


def inspect(path):
    lines = path.read_text().splitlines()
    data = lines[-1].split()
    assert data[0] == 'summary'
    lo, hi, parity, width, layers, modulus, classes, tested, winner, best = map(int, data[1:])
    records = []
    for line in lines[:-1]:
        key, n, count, checked = line.split()
        n, count, checked = map(int, (n, count, checked))
        assert key == 'minimum' and lo <= n <= hi and n % 2 == parity
        proof = witnesses(n)
        assert len(proof) == count, (n, count, proof)
        if records:
            assert count < records[-1]['count'] and checked > records[-1]['checked']
        records.append(dict(n=n, count=count, checked=checked))
    assert records[-1]['n'] == winner and records[-1]['count'] == best
    if hi <= 5000:
        counts = [len(witnesses(n)) for n in range(lo,hi+1) if n%2 == parity]
        assert len(counts) == tested and min(counts) == best
    return dict(file=path.name, lo=lo, hi=hi, parity=parity, retained_classes=classes,
                modulus=modulus, beam_width=width, prime_layers=layers, tested=tested,
                records=records, winner=winner, minimum=best, witnesses=witnesses(winner))


print(json.dumps([inspect(Path(name)) for name in sys.argv[1:]], indent=2))
