"""Exhaust the normalized exponential-line parameters for the H15 field."""
from collections import Counter
from math import gcd, isqrt
import sys


def check(p=33287, coefficient=5, primitive_only=False):
    assert p > 2 and all(p % v for v in range(2, isqrt(p) + 1))
    bounds = [coefficient * (k + 1) * 4**k for k in range(3)]
    assert bounds[-1] < p
    inverse = [0] + [pow(n, -1, p) for n in range(1, bounds[-1] + 1)]
    passed = [0] * len(bounds)
    best = (0, None)
    prime_divisors = [q for q in range(2, p) if (p-1) % q == 0 and all(q % i for i in range(2, isqrt(q)+1))]
    for generator in range(1, p):
        if primitive_only and any(pow(generator, (p-1)//q, p) == 1 for q in prime_divisors):
            continue
        value = 1
        slope = [0]
        for n in range(1, bounds[-1] + 1):
            value = value * generator % p
            slope.append((value - 1) * inverse[n] % p)
        first = set(slope[1:bounds[0] + 1]) - {0}
        passed[0] += len(first)
        counts = Counter(slope[1:bounds[1] + 1])
        second = [c for c in first if counts[c] >= 2]
        passed[1] += len(second)
        counts.update(slope[bounds[1] + 1:])
        passed[2] += sum(counts[c] >= 4 for c in second)
        for c in second:
            size = 1 + counts[c]
            if size > best[0]:
                best = (size, (generator, c, [0] + [n for n in range(1, bounds[-1] + 1) if slope[n] == c]))
    print(f"p={p}, coefficient={coefficient}, bounds={bounds}, primitive_only={primitive_only}")
    print(f"Number of normalized lines passing successive rank tests: {passed}")
    print(f"Maximum occupancy through {bounds[2]} conditional on the first two tests: {best}")
    return passed


def sharp_upper_certificates(p=33287):
    assert len({pow(5, e, p) for e in range(p-1)}) == p - 1
    examples = [(14, 32526, 15792, 15531, [0, 7, 98, 584, 627]),
                (17, 30034, 10437, 30033, [0, 1, 100, 105, 776])]
    for D, root, exponent, slope, marks in examples:
        assert pow(5, exponent, p) == root
        assert all(pow(root, n, p) == (1+slope*n) % p for n in marks)
        assert all(marks[2**k] <= D*(k+1)*4**k for k in range(3))
    D, root, exponent, slope, marks = examples[1]
    assert gcd(exponent, p-1) == 1
    inv = exponent + (p-1)*((exponent-slope) % p)
    shift = (p-1)*((-pow(slope, -1, p)) % p)
    assert gcd(inv, p*(p-1)) == 1
    raw = [(n+shift)*inv for n in marks]
    assert len({v % p for v in raw}) == len(raw)
    assert all(v % p == pow(5, v % (p-1), p) for v in raw)
    assert len({a+b for i, a in enumerate(marks) for b in marks[i:]}) == 15
    print(f"Primitive upper witness inverse multiplier {inv}, rotation {shift}, marks {marks}")


if __name__ == "__main__":
    assert check() == [166417, 181, 0]
    if "--sharp" in sys.argv[1:]:
        assert check(coefficient=13)[2] == 0
        assert check(coefficient=16, primitive_only=True)[2] == 0
        sharp_upper_certificates()
