"""Replay the interval sieve with anchor branching and two final GCD tests."""

from functools import cache
from itertools import product
from math import gcd


def row_mask(sites, modulus, anchor):
    return sum(1 << i for i in sites if (i - anchor) % modulus == 0)


def indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def offset_gcd(mask):
    iterator = indices(mask)
    first = next(iterator, 0)
    divisor = 0
    for x in iterator:
        divisor = gcd(divisor, x - first)
    return divisor


def cover_window(length, moduli):
    """Return one valid witness or None, with no probabilistic pruning."""
    moduli = tuple(moduli)
    rows = {p: [row_mask(range(1, length + 1), p, r) for r in range(p)] for p in moduli}

    @cache
    def solve(mask, remaining):
        if not mask:
            return ()
        if not remaining:
            return None
        anchor = (mask & -mask).bit_length() - 1
        if len(remaining) == 1:
            p, = remaining
            return ((p, anchor % p),) if offset_gcd(mask) % p == 0 else None
        if len(remaining) == 2:
            for p, q in (remaining, remaining[::-1]):
                rest = mask & ~rows[p][anchor % p]
                if offset_gcd(rest) % q == 0:
                    b = next(indices(rest), 0)
                    return ((p, anchor % p), (q, b % q))
            return None
        capacity = sum(max((mask & row).bit_count() for row in rows[p]) for p in remaining)
        if capacity < mask.bit_count():
            return None
        for p in remaining:
            rest = mask & ~rows[p][anchor % p]
            witness = solve(rest, tuple(q for q in remaining if q != p))
            if witness is not None:
                return ((p, anchor % p),) + witness
        return None

    witness = solve((1 << (length + 1)) - 2, moduli)
    if witness is not None:
        assert all(any(b % p == r for p, r in witness) for b in range(1, length + 1))
    return witness, solve.cache_info().misses


def exhaustive_check():
    moduli = (2, 3, 5, 7)
    cases = 0
    for bits in range(1 << len(moduli)):
        primes = [p for i, p in enumerate(moduli) if bits & (1 << i)]
        for L in range(13):
            solved = any(all(any(b % p == r for p, r in zip(primes, residues))
                             for b in range(1, L + 1))
                         for residues in product(*(range(p) for p in primes)))
            witness, _ = cover_window(L, primes)
            assert (witness is not None) == solved, (primes, L)
            cases += 1
    return cases


if __name__ == '__main__':
    print("Agreement with exhaustive residue enumeration:", exhaustive_check(), "cases")
    for x, y in ((23, 39), (29, 45)):
        primes = [p for p in range(2, x + 1) if all(p % d for d in range(2, p))]
        for length in (y, y + 1):
            witness, states = cover_window(length, primes)
            print(f"x={x}, L={length}, cover={witness is not None}, states={states}, witness={witness}", flush=True)
