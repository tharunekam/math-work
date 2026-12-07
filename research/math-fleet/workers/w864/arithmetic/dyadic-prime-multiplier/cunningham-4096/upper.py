"""Exclude candidates that contain each unresolved cyclotomic cofactor whole or omit it."""

from collections import defaultdict
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "cunningham-1024"))
from replay import check_layers, require


def upper_layer(d):
    record = json.loads((HERE / f"factordb-{d}.json").read_text())
    require(all(e == 1 for _, e in record["factors"]), "multiplicity")
    values = [int(p) for p, _ in record["factors"]]
    require(values[0] == 2 and prod(values) == 3**d + 1, "upper product")
    primes, residual = values[1:-1], values[-1]
    for p in primes:
        require(1 < p < 10**9 and all(p % a for a in range(2, isqrt(p)+1)), "upper prime")
    require(pow(2, residual-1, residual) != 1, "composite witness")
    return primes, residual


def products(blocks):
    values = [1]
    for block in blocks:
        values += [p*block for p in values]
    return values


def screened(primes, residuals):
    # Keep the large unresolved numbers out of the two half tables.
    mid = len(primes)//2
    left = products(primes[:mid])
    right = defaultdict(list)
    modulus = 65536
    for divisor in products(primes[mid:]):
        right[divisor % modulus].append(divisor)
    modes = []
    for size in range(len(residuals)+1):
        for whole in combinations(residuals, size):
            fixed = prod(whole)
            counts = {1: 0, 4097: 0}
            hits = []
            for small in left:
                part = fixed*small
                inverse = pow(part % modulus, -1, modulus)
                for residue in counts:
                    candidates = right[(residue*inverse) % modulus]
                    counts[residue] += len(candidates)
                    for r in candidates:
                        n = part*r
                        k = isqrt(isqrt(n-1))
                        if k > 0 and k**4 + 1 == n:
                            hits.append({"k": str(k), "N": str(n)})
            modes.append({"whole_cofactor_digits": list(map(lambda n: len(str(n)), whole)),
                          "residue_counts_including_one": counts, "positive_quartic_hits": hits})
    return modes


def main():
    base = check_layers()[1024]
    primes = sorted(p for p in base if p % 8 == 1)
    require(all(base[p] == 1 for p in primes), "repeated eligible prime")
    residuals = []
    coverage = {}
    for d in (1024, 2048):
        upper_primes, residual = upper_layer(d)
        primes.extend(upper_primes)
        residuals.append(residual)
        blocks = primes + residuals
        require(all(b % 8 == 1 for b in blocks), "eligible residue")
        require(all(gcd(a, b) == 1 for a, b in combinations(blocks, 2)), "overlapping blocks")
        modes = screened(primes, residuals)
        coverage[2*d] = {"prime_blocks": len(primes), "cofactor_blocks": len(residuals),
                         "subset_count": 2**len(blocks), "cofactor_modes": modes}
    print(json.dumps(coverage, indent=2))


if __name__ == "__main__":
    main()
