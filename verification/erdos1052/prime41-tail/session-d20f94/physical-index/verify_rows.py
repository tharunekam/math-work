"""Recheck the numerical order certificates and their exact coverage with Python's modular power."""
from argparse import ArgumentParser
from collections import Counter
import hashlib
import json
from pathlib import Path
import re


def integer_list(value):
    return [int(token.strip()) for token in value.split(',')]


def verify(table, catalogue, anchors):
    text = catalogue.read_text()
    blocks = re.findall(r'primeBlock\d+ : List Nat := \[([^\]]+)\]', text)
    expected_primes = [v for block in blocks for v in integer_list(block)]
    source = anchors.read_text()
    anchor_values = integer_list(re.search(r'def anchors : List Nat := \[([^\]]+)\]', source).group(1))
    rows = [(int(p), mode, [int(n) for n in args.split()])
            for p, mode, args in re.findall(r'\((\d+), \.(two|five|odd|small|split|exceptional)((?: \d+)*)\)', table.read_text())]
    if len(expected_primes) != 305 or len(anchor_values) != 12 or [p for p, _, _ in rows] != expected_primes + anchor_values:
        raise ValueError('The rows differ from the historical catalogue followed by the original anchor list.')
    for p, mode, args in rows:
        one = lambda x, n: 0 <= n < 2**40 and pow(x, n, p) == 1 % p
        if mode == 'two':
            ok = p == 2 and not args
        elif mode == 'five':
            ok = p == 5 and not args
        elif mode == 'odd':
            n, = args
            ok = p > 2 and n % 2 == 1 and one(4, n)
        elif mode == 'small':
            n, = args
            ok = 0 < n < 2657 and 16 % p != 1 % p and one(16, n)
        elif mode == 'split':
            a, b = args
            ok = (16 % p != 1 % p and 0 < a < 2**40 and 0 < b < 2**40
                  and one(16, a * b) and not one(16, a) and not one(16, b))
        else:
            ok = p == 4434496357 and not args and 16 % p != 1 % p and one(16, 369541363)
        if not ok:
            raise ValueError(f'Failed {mode} certificate for {p}')
    return {'rows': len(rows), 'catalogue_entries': len(expected_primes), 'anchors': len(anchor_values),
            'distinct_inputs': len({p for p, _, _ in rows}), 'modes': dict(Counter(mode for _, mode, _ in rows)),
            'source_sha256': {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in (table, catalogue, anchors)}}


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    for arg in ('table', 'catalogue', 'anchors'):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.table, args.catalogue, args.anchors), indent=2))
