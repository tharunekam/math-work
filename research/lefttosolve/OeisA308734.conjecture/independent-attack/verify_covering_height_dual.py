"""Independently certify the minimum tail cost using the fractional dual."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from sympy import factorint


HEIGHT = 2**38


def main():
    # The first omitted powers of 9 and 25 both exceed HEIGHT.
    assert 9**16 > HEIGHT and 25**13 > HEIGHT
    offsets = sorted({
        first * 9**b + second * 25**d
        for first, second in ((1, 1), (4, 1), (1, 4))
        for b in range(16)
        for d in range(13)
        if first * 9**b + second * 25**d <= HEIGHT
    })
    differences = {second - first for first, second in combinations(offsets, 2)}
    collision_primes = {
        int(prime)
        for difference in differences
        for prime in factorint(difference)
        if prime > 3 and prime % 4 == 3
    }
    candidates = []
    for prime in sorted(collision_primes - {7, 11}):
        cost = prime.bit_length() - 1
        largest_class = max(Counter(s % prime for s in offsets).values())
        if 2 * largest_class > cost:
            candidates.append((prime, cost))

    minimum = None
    for r3, r7, r11 in product(range(27), range(7), range(11)):
        survivors = [
            s for s in offsets
            if ((r3 - s) % 3 != 0 or (r3 - s) % 27 in (9, 18))
            and s % 7 != r7 and s % 11 != r11
        ]
        capacities = [
            (max(Counter(s % prime for s in survivors).values(), default=0), cost)
            for prime, cost in candidates
        ]
        slopes = {(1, 2)} | {(w, c) for w, c in capacities if 2 * w > c}
        # At lambda = numerator/denominator, multiply the dual inequality
        # by the denominator before calculating the exact rational bound.
        bound = max(
            Fraction(
                denominator * len(survivors)
                - sum(max(0, denominator * w - numerator * c) for w, c in capacities),
                numerator,
            )
            for numerator, denominator in slopes
        )
        result = (bound, (r3, r7, r11), len(survivors))
        if minimum is None or result < minimum:
            minimum = result

    counts = (len(offsets), len(differences), len(collision_primes), len(candidates))
    print('offsets, differences, inert collision primes >3, candidate tail primes:', *counts)
    print('minimum dual bound, core residues, surviving offsets:', minimum)
    assert counts == (310, 42711, 13539, 33)
    assert minimum == (Fraction(58, 1), (7, 5, 7), 46)


if __name__ == '__main__':
    main()
