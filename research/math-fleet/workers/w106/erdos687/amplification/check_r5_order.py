"""Verify finite R5 moment obstructions without enumerating the primorial period."""

from math import factorial, isqrt, prod


def primes_through(limit):
    marked = bytearray([1]) * (limit + 1)
    marked[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if marked[p]:
            count = (limit - p * p) // p + 1
            marked[p * p::p] = bytes(count)
    return [n for n in range(2, limit + 1) if marked[n]]


def certify(x, exponent_parameter, order):
    cutoff = x * 2 ** ((x.bit_length() - 1) // exponent_parameter)
    primes = primes_through(cutoff)
    small_period = prod(q for q in primes if q <= x)
    mean_floor = cutoff * prod(q - 1 for q in primes) // prod(primes)
    late = sum(4 * q > 3 * cutoff for q in primes)
    assert cutoff >= 11 and late >= order and mean_floor >= 4 * order

    # Lower-bound the true old mean by the floor of the full-sieve mean.
    # The two factorials bound the integer cardinal interpolation weights.
    half = order // 2
    left = small_period * mean_floor * factorial(half) * factorial(order - half)
    right = 2 * cutoff ** 2 * (2 * cutoff) ** order
    assert left > right
    return cutoff, mean_floor, late


if __name__ == "__main__":
    examples = [
        (32, 2, 3, (128, 14, 7)),
        (64, 2, 7, (512, 45, 21)),
        (256, 2, 30, (4096, 275, 125)),
        (1024, 2, 122, (32768, 1768, 787)),
        (4096, 2, 460, (262144, 11795, 5296)),
        (64, 3, 6, (256, 25, 11)),
        (256, 3, 20, (1024, 82, 37)),
        (1024, 3, 127, (8192, 509, 227)),
        (4096, 3, 562, (65536, 3316, 1491)),
    ]
    for x, s, d, expected in examples:
        assert certify(x, s, d) == expected
        print(f"x={x}, s={s}, X={expected[0]}: matching through degree {d}")
