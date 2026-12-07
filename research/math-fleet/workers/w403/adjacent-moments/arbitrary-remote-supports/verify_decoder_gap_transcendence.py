"""Exact finite checks of the exponent and digit estimates in DecoderGapTranscendence.md."""
from fractions import Fraction
from itertools import combinations
from math import factorial
import json


def moment(d, exponents):
    coefficients = [1]
    for e in exponents:
        w = 1 << e
        coefficients.append(0)
        for k in range(len(coefficients) - 1, 0, -1):
            coefficients[k] += w * coefficients[k - 1]
    return sum(c * factorial(d + k - 1) // factorial(d - 1) for k, c in enumerate(coefficients))


def v2(n):
    assert n
    n = abs(n)
    return (n & -n).bit_length() - 1


def decode(a, cutoff):
    low = []
    while (d := a - moment(1, low)):
        e = v2(d)
        if e >= cutoff:
            break
        assert not low or e > low[-1]
        low.append(e)
    return low


def verify():
    counts = dict(prefix_congruences=0, ordinary_lower_bounds=0, exceptional_upper_bounds=0,
                  finite_geometric_bounds=0, rational_combination_tails=0, adic_tail_bounds=0)
    for size in range(4):
        for base in combinations(range(1, 9), size):
            a = moment(3, base)
            for h in [10, 14, 19, 24, 36]:
                low = decode(a, h)
                for extra in [(h,), (h, h+1), (h+2, h+4, h+7)]:
                    total = moment(3, base + extra)
                    assert (total - moment(1, low)) % (1 << h) == 0
                    assert decode(total, h) == low
                    counts['prefix_congruences'] += 1
                    assert factorial(len(low)) * (1 << sum(low)) <= moment(1, low)
                    counts['ordinary_lower_bounds'] += 1
                    n = size + len(extra)
                    assert total < factorial(n+2) * (1 << (sum(base)+sum(extra)))
                    counts['exceptional_upper_bounds'] += 1
    for size in range(2, 6):
        for seq in combinations(range(1, 17), size):
            rho = max(Fraction(y, x) for x,y in zip(seq, seq[1:]))
            bound = sum(rho**(-k) for k in range(1, size))
            assert Fraction(sum(seq[:-1]), seq[-1]) >= bound
            counts['finite_geometric_bounds'] += 1
    for q in (2,3,5,8,9):
        for seq in [(1,4,9,21,48),(2,5,12,26,59),(3,6,14,31,70)]:
            for i in range(1,len(seq)-1):
                e, f = seq[i-1], seq[i]
                for poly in (lambda t:1,lambda t:t,lambda t:t*t+3*t+1):
                    real_tail = sum(Fraction(poly(x), q**x) for x in seq[i:])
                    # For these three nonnegative coefficient polynomials,
                    # P(f+j) <= P(f)(1+j)^2. The full geometric series for
                    # (1+j)^2 at 1/q is q^2(q+1)/(q-1)^3.
                    limit = Fraction(poly(f), q**f) * Fraction(q*q*(q+1), (q-1)**3)
                    assert 0 < real_tail <= limit
                    counts['rational_combination_tails'] += 1
                    adic_tail = sum(poly(x)*q**x for x in seq[i:])
                    assert adic_tail % (q**f) == 0
                    head = sum(poly(x)*q**x for x in seq[:i])
                    assert 0 < head <= 2*poly(e)*q**e
                    counts['adic_tail_bounds'] += 1
    return counts


if __name__ == '__main__':
    print(json.dumps(verify(), sort_keys=True, indent=2))
