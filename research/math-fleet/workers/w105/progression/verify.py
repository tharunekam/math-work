"""Replay progression coverage, every witness, sieve optimality, and the extremal minimum."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
from math import isqrt, prod
from pathlib import Path


def require(condition, label):
    if not condition:
        raise ValueError(label)


def smooth_squares(base, limit):
    """Use the two-exponent restricted roots from the original conjecture."""
    powers = set()
    u = 1
    while u*u <= limit:
        v = u
        while v*v <= limit:
            powers.add(v*v)
            v *= base
        u *= 2
    return powers


def primality(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))


def optimal_uncovered(offsets, primes):
    # A lift equal to s modulo p² cannot certify valuation one. Compute
    # surviving sets, then retain inclusion-minimal options for each p.
    full = (1 << len(offsets))-1
    masks = []
    for p in primes:
        classes = [0] * (p*p)
        coarse = [0] * p
        for i,s in enumerate(offsets):
            classes[s % (p*p)] |= 1 << i
            coarse[s % p] |= 1 << i
        survivors = {full ^ (coarse[r % p] ^ classes[r])
                     for r in range(p*p) if p != 3 or r % 3 == 1}
        smallest = []
        for candidate in sorted(survivors, key=int.bit_count):
            if not any((m & candidate) == m for m in smallest):
                smallest.append(candidate)
        masks.append(smallest)
    def descend(left, i):
        if i == len(masks)-1:
            return min((left & m).bit_count() for m in masks[i])
        return min(descend(left & m, i+1) for m in masks[i])
    return descend(full, 0), [len(row) for row in masks]


def main(root):
    result = json.loads((root/'result.json').read_text())
    low,high = result['interval']
    primes, residues = result['primes'], result['residues_mod_prime_square']
    require((low, high) == (2**49, 2**50) and primes == [3,7,11,19,23], 'search region')
    residue, mod = result['residue'], result['modulus']
    require(mod == 8*prod(p*p for p in primes) and 0 <= residue < mod, 'CRT modulus')
    require(residue % 24 == 7 and [residue % (p*p) for p in primes] == residues, 'CRT class')
    all_norms8 = {(x*x+y*y) % 8 for x in range(8) for y in range(8)}
    left, right = smooth_squares(3, high-1), smooth_squares(5, high-1)
    offsets = sorted({s+t for s in left for t in right if s+t < high and (7-s-t) % 8 in all_norms8})
    left_over = [s for s in offsets if all((residue-s) % p or (residue-s) % (p*p) == 0 for p in primes)]
    best, counts = optimal_uncovered(offsets, primes)
    require(best == len(left_over) == result['remaining'], 'attained global optimum')
    require(len(offsets) == result['total_offsets'] and len(offsets)-best == result['optimal_excluded'],
            'offset counts')
    require(counts == result['maximal_mask_options'] and prod(counts) == result['retained_tuples'],
            'nondominated options')
    witness_file = root / 'witnesses.txt'
    raw = (witness_file.read_bytes() if witness_file.is_file()
           else gzip.decompress((root / 'witnesses.txt.gz').read_bytes()))
    require(hashlib.sha256(raw).hexdigest() == result['witness_stream_sha256'], 'witness digest')
    first = low + ((residue-low) % mod)
    ns = range(first,high,mod)
    lines = raw.splitlines()
    require(len(ns) == len(lines) == result['represented'], 'exhaustive population')
    require(ns[0] == result['first'] and ns[-1] == result['last'], 'progression endpoints')
    histogram = Counter()
    records = {}
    position = {s:i for i,s in enumerate(left_over,1)}
    for n,line in zip(ns,lines):
        supplied,a,b,c,d,x,y = map(int,line.split())
        require(supplied == n and min(a,b,c,d,x,y) >= 0, f'input {n}')
        # Bound the four coordinates before squaring. Each sum is less
        # than 4*2^50, within the unsigned 64-bit range.
        require(max(a,b,c,d) <= 25, f'exponent range at {n}')
        u,v = 2**a * 3**b, 2**c * 5**d
        require(max(u,v,x,y) <= isqrt(n), f'coordinate range at {n}')
        s = u*u + v*v
        require(n == s+x*x+y*y and s in position, f'witness for {n}')
        records[n] = s
        histogram[position[s]] += 1
    require(dict(histogram) == {int(k):v for k,v in result['first_viable_offset_checks'].items()},
            'offset positions')
    n = result['integer_attaining_it']
    bound = result['largest_minimum_offset']
    require(max(records.values()) == records[n] == bound, 'attained maximum')
    supplied = {int(s):p for s,p in result['remaining_smaller_offset_obstructions'].items()}
    require(set(supplied) == {s for s in left_over if s < bound}, 'extremal coverage')
    for s,p in supplied.items():
        require(p % 4 == 3 and primality(p), f'inert obstruction prime at {s}')
        m,valuation = n-s,0
        while m % p == 0:
            m //= p
            valuation += 1
        require(valuation % 2 == 1, f'odd valuation at {s}')
    print(f'Verified {len(ns)} witnesses; {len(offsets)-best} of {len(offsets)} offsets excluded '
          f'at the optimal common residue; maximum minimum offset {bound}.')


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('packet', nargs='?', default=Path(__file__).resolve().parent, type=Path)
    main(parser.parse_args().packet)
