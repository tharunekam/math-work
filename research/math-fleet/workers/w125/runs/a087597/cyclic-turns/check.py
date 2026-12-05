"""Replay the all-width one-sided cyclic jump obstruction using the standard library."""
from itertools import product
from math import comb, gcd, isqrt
import json


def endpoints(digits):
    """Read high to low, including the last-to-first comparison."""
    base = 10 ** len(digits) - 1
    before = digits[-1]
    block = difference = upward = downward = rises = falls = 0
    for value in digits:
        signed = value - before
        block = 10 * block + value
        difference = 10 * difference + abs(signed)
        upward = 10 * upward + max(signed, 0)
        downward = 10 * downward + max(-signed, 0)
        rises += signed > 0
        falls += signed < 0
        before = value
    assert (9 * block - 10 * (upward-downward)) % base == 0
    assert difference == upward + downward
    divisor = gcd(base, 9 * block, difference)
    assert divisor == gcd(base, upward, downward)
    if rises == 1 or falls == 1:
        assert divisor <= 9
        assert isqrt(base // divisor) ** 2 != base // divisor
    return rises == 1 or falls == 1


def one_sided_words(width):
    return 2 * width * (comb(width+9, 9)-10) - 45 * width * (width-1)


def primitive_repetitions(width):
    return sum(one_sided_words(d) for d in range(2,width+1) if width%d == 0)


def direct_primitive(digits):
    for n in range(1,len(digits)+1):
        if len(digits)%n == 0 and digits[:n] * (len(digits)//n) == digits:
            return digits[:n]
    raise AssertionError


def replay():
    cases = {}
    for width in range(1,6):
        total = first = repeated = 0
        for digits in product(range(10),repeat=width):
            total += 1
            first += endpoints(digits)
            repeated += endpoints(direct_primitive(digits))
        assert first == one_sided_words(width)
        assert repeated == primitive_repetitions(width)
        cases[str(width)] = dict(all_words=total,one_sided=first,
                                 primitive_period_one_sided=repeated)
    for width in range(2,1201):
        base = 10**width - 1
        for g in range(1,10):
            assert base%g or isqrt(base//g)**2 != base//g
    return dict(all_words=cases, integer_check_widths=[2,1200],
                exact_counts={str(w):primitive_repetitions(w)
                              for w in (10,100,101,200,1000)})


if __name__ == '__main__':
    print(json.dumps(replay(),sort_keys=True,indent=2))
