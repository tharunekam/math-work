"""Edge-aligned dyadic bins, eliminating enumeration of residuals.

Coordinates x=-center, target window [0,W). Bin origins x=jD. The upper
histogram need not bound arbitrary fractional shifts of these bins.
"""

from collections import Counter
from math import comb, isqrt


def volume(bits, radius):
    if radius < 0:
        return 0
    return sum(comb(bits, j) for j in range(min(bits, radius) + 1))


def histogram(s, m, l, w):
    assert 0 <= w < s and 0 <= l < s
    outer = max(w, l)
    copies = 1 << (outer - l)
    counts = Counter()
    for c in range(m + 1):
        counts[volume(w, m-c)] += copies * 2 * volume(s-outer-1, c)
    return counts


def dual_bound(counts, bad):
    if not bad:
        return sum(b * n for b, n in counts.items())
    # For every bin with t centers, apply integer penalty p*t*(t-1)/2.
    # A multiplier 64 keeps the finite bound an integer upper certificate.
    K = 2 * bad
    scale = 64
    def scaled(p):
        total = K * p
        for b, n in counts.items():
            z = (scale * b + p - 1) // p
            total += n * (scale * b * z - p * z * (z-1) // 2)
        return total
    high = scale * max(counts)
    low = 1
    while high - low > 6:
        a = low + (high - low) // 3
        b = high - (high - low) // 3
        if scaled(a) <= scaled(b):
            high = b
        else:
            low = a
    return min(scaled(p) for p in range(low, high + 1)) // scale


def moment_gate(s, m, l, w, bad):
    counts = histogram(s, m, l, w)
    linear = sum(k * v for k, v in counts.items())
    square = sum(k*k * v for k, v in counts.items())
    # Cauchy and (t-1)^2 <= 2 binom(t,2).
    return linear + isqrt(4 * bad * square), 1 << w


if __name__ == '__main__':
    for l in (18, 19, 20):
        for w in range(l-3, l+1):
            c = histogram(22, 6, l, w)
            print('h=7 s=22 candidate l,w', l, w, 'if bad=0 upper', dual_bound(c, 0), 'W', 1 << w)
