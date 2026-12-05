"""Check the per-window count transition against direct gcd tests for every short shape."""
from collections import Counter
from math import gcd


def unit_mask(start, modulus, width):
    return sum(1 << j for j in range(width) if gcd(start + j, modulus) == 1)


def check(old_modulus, q):
    checked = 0
    for start in range(old_modulus):
        old = unit_mask(start, old_modulus, q)
        lifted = [
            unit_mask(start + r * old_modulus, old_modulus * q, q) for r in range(q)
        ]
        for shape in range(1 << q):
            k = (shape & old).bit_count()
            expected = Counter({k: q - k})
            if k:
                expected[k - 1] += k
            actual = Counter((shape & mask).bit_count() for mask in lifted)
            if actual != expected:
                raise AssertionError((old_modulus, q, start, shape, actual, expected))
            checked += 1
    return checked


if __name__ == '__main__':
    total = sum(
        check(n, q)
        for q in (2, 3, 5, 7, 11, 13)
        for n in range(1, 19)
        if gcd(n, q) == 1
    )
    assert total == 1_646_916
    print(f'{total:,} complete per-start histograms verified')
