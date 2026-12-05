"""Cross-check all A093811 scores with packed generating functions and a hyperbola split."""
from hashlib import sha256
from math import isqrt, prod
from time import perf_counter
import json

LIMIT = 99998
BITS = 32
SQRT = isqrt(LIMIT)
KEEP = (1 << (BITS * (LIMIT + 1))) - 1
BASE_DIGIT = (1 << BITS) - 1


def shifted_polynomial_sum(poly, stride, first=1, stop=10):
    """Multiply by sum j*z^(j*stride), truncating at degree LIMIT."""
    return sum(((poly << (BITS * j * stride) & KEEP) * j
                for j in range(first, stop) if j * stride <= LIMIT), 0) & KEEP


def score_generator(stride):
    """Group g(d) by the number of decimal digits of d.

    Any zero decimal digit has weight zero, so the fixed-width polynomial
    factors into identical 1..9 choices independently at each digit position.
    """
    degree = stride
    place_polynomial = 1
    answer = 0
    while degree <= LIMIT:
        place_polynomial = shifted_polynomial_sum(place_polynomial, degree)
        answer += place_polynomial
        degree *= 10
    return answer & KEEP


def multiples(start, stop, stride):
    """Packed indicators B^(k*stride) for start <= k <= stop."""
    if start > stop:
        return 0
    step = BITS * stride
    def segment(length):
        if length == 0:
            return 0
        half = length // 2
        lower = segment(half)
        paired = lower | lower << (step * half)
        if length % 2 == 1:
            paired |= 1 << (step * (length - 1))
        return paired
    return segment(stop - start + 1) << (start * step)


def main():
    start = perf_counter()
    # d*q = n <= LIMIT guarantees either q <= SQRT or d <= SQRT.
    packed = sum(score_generator(q) for q in range(1, SQRT + 1))
    for d in range(1, SQRT + 1):
        packed += prod(map(int, str(d))) * multiples(SQRT + 1, LIMIT // d, d)
    # Any one coefficient is bounded by the sum of every positive digit
    # product with at most five digits, i.e., sum(45^j, j=1..5).
    global_upper_bound = sum(45 ** width for width in range(1, 6))
    assert global_upper_bound < 1 << (BITS - 1)
    packed_bytes = packed.to_bytes((LIMIT + 1) * 4, 'little')
    digest = sha256(packed_bytes[4:]).hexdigest()
    assert digest == 'c9b41906581f543f707b182f08b7621381a9788e22456a50b3c1df1d4d4c6d9d'
    scores = [int.from_bytes(packed_bytes[i:i+4], 'little') for i in range(0, len(packed_bytes), 4)]
    peak = scores[LIMIT]
    # Unsigned packed comparison for all positions below the target: the
    # upper bit appears exactly in the lanes whose score reaches the peak.
    mask = multiples(1, LIMIT - 1, 1)
    surplus = packed + ((1 << (BITS - 1)) - peak) * mask
    assert surplus & (mask << (BITS - 1)) == 0
    print(json.dumps({'target': LIMIT, 'targetScore': peak, 'priorMaximum': max(scores[1:LIMIT]),
                      'globalCoefficientUpperBound': global_upper_bound,
                      'hyperbolaBlocks': 2 * SQRT, 'scoreDigestLE32': digest,
                      'elapsedSeconds': round(perf_counter() - start, 3)}, indent=2))


if __name__ == '__main__':
    main()
