"""Dyadic-label encoder and pair decoder for the Erdős 39 block conditions."""

from itertools import combinations_with_replacement
from math import isqrt


def label(a):
    return max(0, a.bit_length() - 1)


def signed_label(j):
    return -j if j % 2 else j


def low_bits(n, width):
    assert n >= 0
    return n if n.bit_length() <= width else n % (1 << width)


def layout(k, fixed):
    e = fixed * k if fixed else k * k
    after = e + fixed if fixed else (k + 1)**2
    s = (1 << e) - 1
    w = (1 << after) - (1 << e)
    ell = after - e
    return e, s, w, ell, s + e + 3*k


def encode(a, fixed=None):
    assert a >= 0 and (fixed is None or fixed >= 1)
    if not a:
        return 0
    j, k, result = label(a), 0, 0
    while True:
        e, s, w, ell, b = layout(k, fixed)
        if s > j:
            break
        source = low_bits(a >> s, w)
        tag = low_bits(j >> e, ell)
        if j % 2:
            tag = -tag
        result += ((source << (ell + 2)) + tag) << b
        k += 1
    assert result > 0
    return result


def recover_labels(total, tag):
    if not total:
        assert tag == 0
        return (0, 0)
    t = label(total)
    candidates = []
    for maximum in range(max(0, t - 1), t + 1):
        other_tag = tag - signed_label(maximum)
        other = abs(other_tag)
        if other <= maximum and signed_label(other) == other_tag:
            candidates.append((other, maximum))
    assert len(candidates) == 1
    return candidates[0]


def decode_pair(z, fixed=None):
    """Decode valid sums of two encoded naturals, including encoded zero."""
    assert z >= 0 and (fixed is None or fixed >= 1)
    k, total, tag = 0, 0, 0
    while z:
        e, s, w, ell, _ = layout(k, fixed)
        lower = -2*((1 << ell) - 1)
        bits = w + ell + 3
        digit = lower + low_bits(z - lower, bits)
        z = (z - digit) >> bits
        signed_piece = lower + low_bits(digit - lower, ell + 2)
        assert lower <= signed_piece <= -lower
        source_piece = (digit - signed_piece) >> (ell + 2)
        assert source_piece >= 0 and ((source_piece + 1)//2).bit_length() <= w
        total += source_piece << s
        tag += signed_piece << e
        k += 1
    return total, recover_labels(total, tag)


def check():
    max_input = 383
    pairs = list(combinations_with_replacement(range(max_input+1), 2))
    boundary = sorted({0, 1, 2, 3} | {
        (1 << r) + d for r in (2, 3, 4, 7, 8, 14, 15, 16, 17, 31, 63, 64, 127,
                               255, 509, 510, 511, 512, 513, 1024, 4096, 65535, 65536)
        for d in (-1, 0, 1)})
    stress_pairs = [(a, b) for a in boundary for b in (0, 1, 2, a, max(0, a-1), a+1)]
    results = []
    for fixed in (1, 2, 4, None):
        codes = {a: encode(a, fixed) for a in range(max_input+1)}
        assert len(set(codes.values())) == len(codes)
        for a in {x for pair in stress_pairs for x in pair}:
            codes[a] = encode(a, fixed)
        for a, code in codes.items():
            if not a:
                assert code == 0
                continue
            j = label(a)
            k = label(j+1)//fixed if fixed else isqrt(label(j+1))
            after = (k+1)*fixed if fixed else (k+1)**2
            assert code.bit_length() <= j + after + 3*k + 3
        decodings = {}
        for a, b in pairs:
            z = codes[a] + codes[b]
            expected = (a+b, tuple(sorted((label(a), label(b)))))
            if z in decodings:
                assert decodings[z] == expected
            else:
                decodings[z] = decode_pair(z, fixed)
                assert decodings[z] == expected
        for a, b in stress_pairs:
            assert decode_pair(codes[a]+codes[b], fixed) == (
                a+b, tuple(sorted((label(a), label(b)))))
        results.append((fixed or "squares", len(pairs), len(stress_pairs), len(decodings)))
    return results


if __name__ == "__main__":
    for result in check():
        print("layout, exhaustive pairs, boundary pairs, distinct small sums:", *result)
