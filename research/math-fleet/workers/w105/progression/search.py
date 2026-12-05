"""Optimize a finite prime-square sieve and search every n in its resulting progression."""
from collections import Counter
import gzip
import hashlib
from itertools import product
import json
from math import prod
from pathlib import Path

from sympy import factorint
from sympy.solvers.diophantine.diophantine import prime_as_sum_of_two_squares


LOW, HIGH = 2**49, 2**50
PRIMES = (3, 7, 11, 19, 23)
BASE = Path(__file__).resolve().parent


def powers(base, high):
    value = 1
    while value < high:
        yield value
        value *= base


def primitive_shapes(high):
    shapes = {}
    for a,c in [(0,0), (1,0), (0,1)]:
        for b,u in enumerate(powers(9, high)):
            for d,v in enumerate(powers(25, high)):
                s = 4**a*u + 4**c*v
                if s < high:
                    shapes.setdefault(s, (a,b,c,d))
    return dict(sorted(shapes.items()))


def maximal_masks(offsets, p):
    masks = {}
    for r in range(1 if p == 3 else 0, p*p, 3 if p == 3 else 1):
        mask = sum(1 << i for i,s in enumerate(offsets) if (r-s) % p == 0 and (r-s) % (p*p))
        masks.setdefault(mask, r)
    return sorted((r, m) for m,r in masks.items()
                  if not any(m != other and (m | other) == other for other in masks))


def optimal_lifts(offsets):
    options = [maximal_masks(offsets, p) for p in PRIMES]
    best = -1
    for group in product(*options):
        (r0,m0),(r1,m1),(r2,m2),(r3,m3),(r4,m4) = group
        mask = m0 | m1 | m2 | m3 | m4
        size = mask.bit_count()
        if size > best:
            best, best_mask, residues = size, mask, [r0,r1,r2,r3,r4]
    return residues, best_mask, [len(row) for row in options]


def crt_pair(a, m, b, k):
    return a + m * ((b-a) * pow(m, -1, k) % k)


def combine(u, v):
    x,y = u
    s,t = v
    return abs(x*s - y*t), abs(x*t + y*s)


def find_norm(m):
    if m == 0:
        return (0,0)
    # Quickly recognize exact odd valuations at common inert primes.
    for p in (3,7,11,19,23,31,43,47,59,67,71,79,83,103,107,127,131,139,151):
        if m % p == 0 and m % (p*p):
            return None
    factors = factorint(m)
    if any(p % 4 == 3 and e % 2 for p,e in factors.items()):
        return None
    scale = prod(int(p)**(e//2) for p,e in factors.items())
    value = (1,0)
    for p,e in sorted(factors.items()):
        if e % 2:
            point = (1,1) if p == 2 else prime_as_sum_of_two_squares(int(p))
            value = combine(value, point)
    return tuple(sorted((value[0]*scale,value[1]*scale)))


def main():
    shapes = primitive_shapes(HIGH)
    offsets = list(shapes)
    residues, excluded, counts = optimal_lifts(offsets)
    rem = [s for i,s in enumerate(offsets) if not (excluded >> i) & 1]
    # n = 7 modulo 8 and n = 1 modulo 3 imply n = 7 modulo 24.
    residue, modulus = 7, 8
    for p,r in zip(PRIMES, residues):
        residue = crt_pair(residue, modulus, r, p*p)
        modulus *= p*p
    first = LOW + (residue - LOW) % modulus
    rows = []
    failures = []
    histogram = Counter()
    largest = (0, None)
    for n in range(first, HIGH, modulus):
        found = False
        for i,s in enumerate(rem, 1):
            if s > n:
                break
            pair = find_norm(n-s)
            if pair is None:
                continue
            a,b,c,d = shapes[s]
            x,y = pair
            if n != (2**a * 3**b)**2 + (2**c * 5**d)**2 + x*x + y*y:
                raise ArithmeticError("Invalid norm reconstruction")
            rows.append((n,a,b,c,d,x,y))
            histogram[i] += 1
            if s > largest[0]:
                largest = (s,n)
            found = True
            break
        if not found:
            failures.append(n)
    if failures:
        raise ArithmeticError(f"Escalate every candidate for a separate full-exponent proof: {failures}")
    raw = ''.join(' '.join(map(str,row)) + '\n' for row in rows).encode()
    with (BASE/'witnesses.txt.gz').open('wb') as out:
        with gzip.GzipFile(filename='',mode='wb',fileobj=out,mtime=0,compresslevel=9) as compressed:
            compressed.write(raw)
    bound, extremal = largest
    earlier = {}
    for s in rem:
        if s >= bound:
            break
        factors = factorint(extremal - s)
        earlier[s] = min(int(p) for p,e in factors.items() if p % 4 == 3 and e % 2)
    result = {"interval":[LOW,HIGH], "primes":PRIMES, "residues_mod_prime_square":residues,
              "maximal_mask_options":counts,"retained_tuples":prod(counts),"total_offsets":len(offsets),
              "optimal_excluded":excluded.bit_count(),"remaining":len(rem),"residue":residue,"modulus":modulus,
              "first":first,"last":rows[-1][0],"represented":len(rows),"first_viable_offset_checks":dict(sorted(histogram.items())),
              "largest_minimum_offset":largest[0],"integer_attaining_it":largest[1],
              "remaining_smaller_offset_obstructions":earlier,
              "witness_stream_sha256":hashlib.sha256(raw).hexdigest()}
    (BASE/'result.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,sort_keys=True))


if __name__ == '__main__':
    main()
