"""Classify positive triangular m with A040115(m) = floor(m/10)."""
from math import isqrt

# Table A, D. H. Lehmer, Illinois Journal of Mathematics 8 (1964), 57–79.
MAX_31_SMOOTH_PAIR_START = 1_611_308_699


def triangular(value):
    discriminant = 8 * value + 1
    return isqrt(discriminant) ** 2 == discriminant


def differences(value):
    word = list(map(int, str(value)))
    return int("0" + "".join(str(abs(a - b)) for a, b in zip(word, word[1:])))


def doubling_prefixes():
    for first in range(1, 10):
        value, digit = 0, first
        while digit < 10:
            value = 10 * value + digit
            yield value
            digit *= 2


def main():
    M = MAX_31_SMOOTH_PAIR_START
    largest_input = M * (M + 1) // 2
    prefixes = sorted(doubling_prefixes())
    assert prefixes == [1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 24, 36, 48, 124, 248, 1248]
    cases = []
    tested = 0
    for prefix in prefixes:
        m = prefix
        while m <= largest_input:
            tested += 1
            assert differences(m) == m // 10
            if triangular(m):
                cases.append((m, differences(m), triangular(differences(m))))
            m *= 10
    cases.sort()
    assert [m for m, _, _ in cases] == [1, 3, 6, 10, 36, 120, 300]
    assert [m for m, _, both in cases if both] == [1, 3, 6, 10, 36]
    print("decimal templates tested:", tested)
    print("positive triangular cases (input, transform, triangular output):", cases)


if __name__ == "__main__":
    main()
