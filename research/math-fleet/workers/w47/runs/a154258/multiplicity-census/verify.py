"""Independently reconstruct and check every census histogram with shifted prime arrays."""
import sys
from collections import Counter
from math import isqrt
from pathlib import Path
import numpy as np


def verify(filename):
    lines = Path(filename).read_text().splitlines()
    high = int(lines[0].split()[1])
    prime = np.ones(high + 1, dtype=np.bool_)
    prime[:2] = False
    for p in range(2, isqrt(high) + 1):
        if prime[p]:
            prime[p*p::p] = False
    prime[2] = False
    fib = [0, 1]
    while fib[-1] < high:
        fib.append(fib[-1] + fib[-2])
    shifts = Counter(a + b*b for a in fib[2:] for b in fib[2:]
                     if (a % 2 or b % 2) and a+b*b <= high)
    observed = []
    for parity in (1, 0):
        first = 5 if parity else 6
        for ordered in (0, 1):
            counts = np.zeros(high+1, dtype=np.uint16)
            mass = 0
            for d, multiplicity in shifts.items():
                if d % 2 == parity:
                    continue
                weight = multiplicity if ordered else 1
                mass += weight
                for _ in range(weight):
                    counts[d:] += prime[:high+1-d]
            assert mass < 65536
            seq = counts[first::2]
            histogram = np.bincount(seq)
            observed.append(f"CENSUS {high} {parity} {ordered} {mass} {int(seq.sum())}")
            for value, size in enumerate(histogram):
                if size:
                    locations = seq == value
                    lo = int(np.argmax(locations))
                    hi = len(seq)-1-int(np.argmax(locations[::-1]))
                    observed.append(f"{value} {size} {first+2*lo} {first+2*hi}")
    assert observed == lines, (filename, next(((x,y) for x,y in zip(observed, lines) if x!=y), None))
    print(f"Independent shifted-array census agrees for every bucket through {high}.",flush=True)


if __name__ == "__main__":
    for path in sys.argv[1:]:
        verify(path)
