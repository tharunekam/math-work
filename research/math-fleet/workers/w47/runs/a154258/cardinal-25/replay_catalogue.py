"""Rebuild the retained prime classes with interleaved buckets and SymPy."""
import argparse
from hashlib import sha256
import json

from sympy import factorint


def replay(parity):
    height = 10**15
    fallback = 4
    fib = [1, 2]
    while fib[-1] < height:
        fib.append(fib[-1] + fib[-2])
    shifts = sorted({s + t*t for s in fib for t in fib
                     if s + t*t <= height and (s % 2 or t % 2)
                     and (s + t*t) % 2 != parity})
    differences = set()
    for b in range(fallback):
        bucket = shifts[b::fallback]
        for j, upper in enumerate(bucket):
            for lower in bucket[:j]:
                d = upper - lower
                differences.add(d // (d & -d))
    candidates = set()
    for d in differences:
        factors = factorint(d)
        product = 1
        for q, e in factors.items():
            product *= q**e
            candidates.add(int(q))
        assert product == d
    classes = []
    for q in sorted(candidates):
        buckets = {}
        for i, shift in enumerate(shifts):
            buckets.setdefault(shift % q, []).append(i)
        hits = sorted((v for v in buckets.values() if len(v) > fallback),
                      key=lambda v: (-len(v), v[0]))
        if hits:
            classes.append([q,hits])
    payload = json.dumps(classes, separators=(',', ':')).encode('ascii')
    return dict(parity=parity, fallback=fallback, height=height,
                shifts=len(shifts), odd_differences=len(differences),
                prime_candidates=len(candidates), retained=len(classes),
                matrix_sha256=sha256(payload).hexdigest())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('parity', type=int, choices=(0,1))
    print(json.dumps(replay(parser.parse_args().parity)), flush=True)
