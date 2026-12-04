"""Stress-test 7 mod 8 above 2^60 via CRT beam search and certified norm checks."""

import bisect
import heapq
import json
from math import isqrt
from sympy import factorint, primerange

LO, HI = 2**60, 2**61
PRESIEVE_PRIMES = [7, 11, 19, 23, 31, 43, 47, 59, 67]
BEAM_WIDTH, FINALISTS = 64, 96


def offsets(limit):
    result = {}
    for a, c in ((0, 0), (0, 1), (1, 0)):
        b, left = 0, 4**a
        while left <= limit:
            d, right = 0, 4**c
            while left + right <= limit:
                result.setdefault(left + right, (a, b, c, d))
                d += 1
                right *= 25
            b += 1
            left *= 9
    return result


def masks(sums, modulus):
    result = {}
    for i, s in enumerate(sums):
        r = s % modulus
        result[r] = result.get(r, 0) | (1 << i)
    return result


def lift(r, modulus, j, p):
    return r + modulus * ((j - r) * pow(modulus, -1, p) % p)


def select_classes(sums):
    all_bits = (1 << len(sums)) - 1
    mod3, mod9 = masks(sums, 3), masks(sums, 9)
    beam = [(all_bits & ~(mod3.get(j % 3, 0) ^ mod9.get(j, 0)),
             lift(7, 8, j, 9)) for j in range(9)]
    modulus = 72
    for p in PRESIEVE_PRIMES:
        cover = masks(sums, p)
        pool = []
        for remaining, r in beam:
            for j in range(p):
                child = remaining & ~cover.get(j, 0)
                pool.append((child.bit_count(), lift(r, modulus, j, p), child))
        pool.sort()
        # Deduplicate strategy choices that exclude exactly the same offsets.
        seen = set()
        beam = []
        for _, r, remaining in pool:
            if remaining in seen:
                continue
            seen.add(remaining)
            beam.append((remaining, r))
            if len(beam) == BEAM_WIDTH:
                break
        modulus *= p
    return modulus, sorted(r for _, r in beam)


def select_finalists(sums, modulus, residues):
    # Mark only valuation exactly one here. All p^2 multiples survive this screen.
    screens = [(p, p*p, masks(sums, p), masks(sums, p*p))
               for p in primerange(3, 1000) if p % 4 == 3]
    top, tested = [], 0
    for r in residues:
        start = LO + (r - LO) % modulus
        for n in range(start, HI, modulus):
            tested += 1
            count = bisect.bisect_right(sums, n)
            remaining = (1 << count) - 1
            for p, sq, base, lifted in screens:
                remaining &= ~(base.get(n % p, 0) ^ lifted.get(n % sq, 0))
            size = remaining.bit_count()
            item = (-size, -n, remaining)
            if len(top) < FINALISTS:
                heapq.heappush(top, item)
            else:
                heapq.heappushpop(top, item)
    return tested, sorted((-size, -n, rem) for size, n, rem in top)


def compose(u, v):
    a, b = u
    c, d = v
    return (a*c-b*d, a*d+b*c)


def prime_norm(p):
    if p == 2:
        return 1, 1
    a = 2
    while pow(a, (p-1)//2, p) == 1:
        a += 1
    t = pow(a, (p-1)//4, p)
    u, v = p, t
    while v*v > p:
        u, v = v, u % v
    other = isqrt(p-v*v)
    assert other*other + v*v == p
    return v, other


def full_check(n, sums, offset_map, surviving):
    hits = []
    while surviving:
        bit = surviving & -surviving
        surviving ^= bit
        s = sums[bit.bit_length()-1]
        residual = n-s
        factors = {int(p): int(e) for p, e in factorint(residual).items()}
        if any(p % 4 == 3 and e % 2 for p, e in factors.items()):
            continue
        pair = 1, 0
        for p, e in factors.items():
            if p % 4 == 3:
                scalar = p**(e//2)
                pair = (pair[0]*scalar, pair[1]*scalar)
            else:
                norm = prime_norm(p)
                for _ in range(e):
                    pair = compose(pair, norm)
        x, y = map(abs, pair)
        a, b, c, d = offset_map[s]
        assert (2**a*3**b)**2 + (2**c*5**d)**2 + x*x+y*y == n
        hits.append([s, a, b, c, d, x, y])
    return hits


def main():
    offset_map = offsets(HI-1)
    sums = sorted(offset_map)
    modulus, residues = select_classes(sums)
    tested, top = select_finalists(sums, modulus, residues)
    result = []
    for size, n, remaining in top:
        hits = full_check(n, sums, offset_map, remaining)
        if not hits:
            raise RuntimeError(f"potential counterexample {n}; independent verification needed")
        result.append((len(hits), n, size, hits))
    result.sort()
    minhits, min_n, min_screen, min_reps = result[0]
    print(json.dumps({"interval": [LO, HI], "beam_width": len(residues), "modulus": modulus,
             "distinct_offsets": len(sums), "integers_scored": tested,
             "screen_primes_through": 997, "finalists": len(top),
             "finalists_screen_count_range": [top[0][0], top[-1][0]],
             "min_hit_count_over_finalists": minhits, "min_n": min_n,
             "min_n_screen_survivors": min_screen, "min_n_representations": min_reps,
             "all_finalists_first_witness": [[n, *hits[0][1:]] for _, n, _, hits in result]},
             separators=(",", ":")))


if __name__ == "__main__":
    main()
