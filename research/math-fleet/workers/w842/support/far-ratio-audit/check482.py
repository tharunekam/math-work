"""Certify every published margin using positive polynomial products and integer intervals.

Scaled dyadic coefficients enclose the coefficients of the tilted generating
polynomial F(2X/5). Truncated products preserve all coefficients up to r.
Integer packing computes each convolution exactly before the outward rounding.
"""
import hashlib
import json
from math import comb, isqrt
from pathlib import Path
import sys

BITS = 112
WORD_BYTES = 32
ONE = 1 << BITS
EXTRA = 80


def order(s):
    m_min = (s - 2) * (s - 3) // 2 + 3
    cap = 482 * m_min
    def good(q):
        return (4 * q - 1) * (4 * q - 2) // 2 + 2 < cap
    lo, hi = 0, isqrt(2 * cap) + 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if good(mid):
            lo = mid
        else:
            hi = mid
    assert good(lo) and not good(lo + 1)
    return lo


def label(degree, p, q):
    low, high = [ONE], [ONE]
    for j in range(1, degree + 1):
        a = ONE * p * comb(degree, j) * (2 ** j)
        b = q * 5 ** j
        low.append(a // b)
        high.append((a + b - 1) // b)
    return low, high, -BITS


def pack(a):
    return int.from_bytes(b"".join(v.to_bytes(WORD_BYTES, "little") for v in a), "little")


def convolve(a, b, limit):
    n = min(limit + 1, len(a) + len(b) - 1)
    # At most r+1 terms contribute to any coefficient. These actual upper
    # bounds forbid carries across the 256-bit words.
    assert min(len(a), len(b)) * max(a) * max(b) < 1 << (8 * WORD_BYTES)
    packed = pack(a) * pack(b)
    byte_count = n * WORD_BYTES
    data = (packed & ((1 << (8 * byte_count)) - 1)).to_bytes(byte_count, "little")
    return [int.from_bytes(data[i:i + WORD_BYTES], "little")
            for i in range(0, byte_count, WORD_BYTES)]


def product(x, y, limit):
    low = convolve(x[0], y[0], limit)
    high = convolve(x[1], y[1], limit)
    shift = max(0, max(high).bit_length() - BITS)
    ceil_offset = (1 << shift) - 1
    return ([a >> shift for a in low], [(b + ceil_offset) >> shift for b in high],
            x[2] + y[2] + shift)


def power(x, n, limit):
    answer = ([1], [1], 0)
    while n:
        if n & 1:
            answer = product(answer, x, limit)
        n >>= 1
        if n:
            x = product(x, x, limit)
    return answer


def check(s, q, published):
    assert order(s) == q
    r = (s + 1) // 2
    assert q > EXTRA + r and 3 * q > 10 * EXTRA + 9 * r
    m = 6 * q + EXTRA
    p = 96 * 15625 * s
    t = 100 * 102024 * (4 * q - s)
    assert 0 < p < t
    x = product(power(label(6, p, t), q - EXTRA, r), power(label(7, p, t), EXTRA, r), r)
    lo, hi, e = x[0][r], x[1][r], x[2]
    assert 0 < lo <= hi
    # C_r = [X^r]F(X) belongs to [lo,hi] * 2^e * (5/2)^r.
    # Multiply C_r^4 by (t/p)^s / C(m,r)^3 for the dense-tuple bound.
    dnum = 5 ** (4 * r) * t ** s << max(0, 4 * e - 4 * r)
    dden = comb(m, r) ** 3 * p ** s << max(0, 4 * r - 4 * e)
    cnum = 2 * (30 * q + 12 * EXTRA) ** 2
    cden = m * (m - 1)
    common_den = dden * cden
    allowed = (EXTRA - 2) * common_den - cnum * dden
    def margin(v):
        return 10 ** 6 * (allowed - v ** 4 * dnum * cden) // common_den
    a, b = margin(hi), margin(lo)
    assert 0 < a == b == published, (s, q, published, a, b)
    return a


if __name__ == "__main__":
    table = Path(sys.argv[1]).read_bytes()
    data = json.loads(table)
    assert [row[0] for row in data] == list(range(76, 993))
    digest = hashlib.sha256(json.dumps(data, separators=(",", ":")).encode()).hexdigest()
    assert digest == "488ba95ceb9c1810e9ad14cf220010b29595d79bbf8151bc775dc4b3bf674ee3"
    margins = [check(*row) for row in data]
    loc = margins.index(min(margins))
    print(json.dumps(dict(rows=len(data), inclusive_S=[data[0][0], data[-1][0]],
                          first_q=data[0][1], last_q=data[-1][1],
                          minimum_margin_millionths=margins[loc], minimum_at=data[loc][0],
                          rows_sha256=digest, mantissa_bits=BITS, packed_word_bits=8 * WORD_BYTES)))
