"""Check the fixed-input obstruction criterion against independent direct enumeration."""
from math import isqrt
import json


def powers(base, bound):
    value = 1
    while value <= bound:
        yield value
        value *= base


def primes_through(bound):
    prime = bytearray([1]) * (bound + 1)
    prime[0:2] = bytes(2)
    for p in range(2, isqrt(bound) + 1):
        if prime[p]:
            for multiple in range(p * p, bound + 1, p):
                prime[multiple] = 0
    return [p for p in range(3, bound + 1, 4) if prime[p]]


def valuation(p, r):
    exponent = 0
    while r % p == 0:
        exponent += 1
        r //= p
    return exponent


def run(bound):
    norms = {x*x + y*y for y in range(isqrt(bound) + 1)
             for x in range(min(y, isqrt(bound-y*y)) + 1)}
    inert = primes_through(isqrt(bound) + 16)
    roots3 = {u * v for u in powers(2, isqrt(bound))
              for v in powers(3, isqrt(bound) // u)}
    roots5 = {u * v for u in powers(2, isqrt(bound))
              for v in powers(5, isqrt(bound) // u)}
    offsets = {(u*u, v*v) for u in roots3 for v in roots5 if u*u + v*v <= bound}
    three = [(a*rb, c*sd, scale) for rb in powers(9, bound) for sd in powers(25, bound)
             for a, c, scale in [(1, 1, 1), (4, 1, 2), (1, 4, 2)] if a*rb+c*sd <= bound]
    assert len(three) == len({(u,v) for u,v,_ in three})
    tested = successes = terminal = failures = 0
    for n in range(7, bound + 1, 8):
        p0, q0 = [p for p in inert if n % p][:2]
        direct = {(u,v) for u,v in offsets if n-u-v in norms}
        reconstructed = set()
        for u,v,scale in three:
            if u + v > n:
                continue
            r, rem = divmod(n-u-v, scale)
            assert rem == 0 and r % 4 == 1
            tested += 1
            bad = any(valuation(p, r) % 2 for p in inert if p*(p+4) <= r and n % p)
            assert (not bad) == (n-u-v in norms)
            if bad:
                failures += 1
            else:
                successes += 1
                reconstructed.add((u,v))
            if r < p0*q0:
                assert not bad
                terminal += 1
        assert reconstructed == direct
    return dict(bound=bound, inputs=len(range(7,bound+1,8)), pairs=tested,
                successful=successes, failed=failures, in_terminal_interval=terminal)


if __name__ == "__main__":
    print(json.dumps(run(32767), sort_keys=True))
