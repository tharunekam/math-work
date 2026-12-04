"""Check local/full LCM examples and the integer counts underlying the proof."""
from fractions import Fraction
from math import comb, floor, gcd, isqrt, lcm, prod
import json


def primes(cutoff):
    return [p for p in range(2, cutoff + 1)
            if all(p % i for i in range(2, isqrt(p) + 1))]


def valuation(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def block(n, k):
    entries = range(n + 1, n + k + 1)
    return prod(entries), lcm(*entries)


cases = [(5, 20, 225, 280, 3, 2), (9, 27, 765, 1278, 5, 2),
         (12, 36, 624, 1248, 21, 1), (20, 60, 2280, 4580, 18, 1)]
examples = []
for k, Y, n, m, b, a in cases:
    assert m >= n + k
    Pn, Mn = block(n, k)
    Pm, Mm = block(m, k)
    ps = primes(Y)
    for p in ps:
        assert valuation(Mn, p) == valuation(Mm, p)
    defect = Fraction(Pm // Mm, Pn // Mn)
    assert defect == Fraction(b, a) and Mn != Mm
    actual = Fraction(Pm, Pn)
    assert actual != defect and actual / defect == Fraction(Mm, Mn)
    ceiling = lcm(*range(1, k + 1)) // k
    assert ceiling % (a * b) == 0
    sep = next(p for p in primes(m + k) if valuation(Mn, p) != valuation(Mm, p))
    examples.append([k, Y, n, m, str(actual), str(defect), sep])

checks = 0
for k in range(1, 19):
    for Y in [2, 5, 2 * k + 1]:
        ps = primes(Y)
        for N in [19, 31, 72]:
            for X in [0, 1, 1001, 2**200 - 1]:
                blocks = [block(X + j*k, k)[1] for j in range(N)]
                remove = set()
                truncated = [0] * N
                for p in ps:
                    base, power = 0, 1
                    while power * p <= k:
                        base += 1
                        power *= p
                    cap, cap_power = base, power
                    while cap_power * p <= N*k:
                        cap += 1
                        cap_power *= p
                    vals = [valuation(M, p) for M in blocks]
                    assert min(vals) >= base
                    if X == 0:
                        assert sum(v-base for v in vals) < 2*N
                    drop = {j for j, v in enumerate(vals) if v > cap}
                    assert len(drop) <= 1
                    remove.update(drop)
                    for j, v in enumerate(vals):
                        truncated[j] += min(v, cap) - base
                assert len(remove) <= len(ps)
                assert sum(truncated) < 4*N*len(ps)
                for s in [len(ps)]:
                    assert 2*(comb(9*s, s)+s+1)//2-s > comb(9*s, s)
                checks += 1
print(json.dumps(dict(examples=examples, windows=checks), sort_keys=True))
