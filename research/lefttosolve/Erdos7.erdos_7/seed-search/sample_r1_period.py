"""Propose one assignment for the eight-prime period from a fixed uniform sample."""
import json
from itertools import product
from math import prod

import numpy as np


FACTORS = [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1)]
PERIOD = prod(p**e for p, e in FACTORS)
DIVISORS = sorted(prod(p**i for (p, _), i in zip(FACTORS, exponents))
                  for exponents in product(*(range(e+1) for p, e in FACTORS))
                  if any(exponents))
SEED = 63201
SAMPLE_SIZE = 100000
SMALL_CUTOFF = 32768
SWEEPS = 7


def choose(modulus, digits, free, rng):
    observed = digits[free]
    if not len(observed):
        return 0
    if modulus <= SMALL_CUTOFF:
        scores = np.bincount(observed, minlength=modulus)
        options = np.flatnonzero(scores == scores.max())
    else:
        options, scores = np.unique(observed, return_counts=True)
        options = options[scores == scores.max()]
    return int(options[rng.integers(len(options))])


def search():
    rng = np.random.Generator(np.random.PCG64(SEED))
    points = rng.integers(PERIOD, size=SAMPLE_SIZE, dtype=np.int64)
    counts = np.zeros(SAMPLE_SIZE, dtype=np.int16)
    residues = {}
    small = [d for d in DIVISORS if d <= SMALL_CUTOFF]
    for sweep in range(SWEEPS):
        order = small if sweep == 0 else rng.permutation(small)
        for d in order:
            d = int(d)
            digits = points % d
            if d in residues:
                counts -= digits == residues[d]
            residues[d] = choose(d, digits, counts == 0, rng)
            counts += digits == residues[d]
    for d in DIVISORS:
        if d > SMALL_CUTOFF:
            digits = points % d
            residues[d] = choose(d, digits, counts == 0, rng)
            counts += digits == residues[d]
    return dict(period=PERIOD, factorization=FACTORS, seed=SEED, sample_size=SAMPLE_SIZE,
                small_cutoff=SMALL_CUTOFF, small_sweeps=SWEEPS, numpy_version=np.__version__,
                sample_holes=int(np.count_nonzero(counts == 0)),
                residues=[residues[d] for d in DIVISORS])


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":")))
