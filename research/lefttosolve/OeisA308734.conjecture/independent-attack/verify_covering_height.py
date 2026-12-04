"""Certify a lower bound on the product of primes in a class-7 offset cover."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import isqrt


HEIGHT = 2**38
CORE = (7, 11)
MIN_SLOPE = Fraction(1, 2)


def offsets():
    values = set()
    for first, second in ((1, 1), (4, 1), (1, 4)):
        left = first
        while left < HEIGHT:
            right = second
            while left + right <= HEIGHT:
                values.add(left + right)
                right *= 25
            left *= 9
    return sorted(values)


def primes_to(limit):
    is_prime = bytearray([1]) * (limit + 1)
    is_prime[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if is_prime[p]:
            count = (limit - p*p) // p + 1
            is_prime[p*p::p] = bytes(count)
    return [p for p in range(2, limit + 1) if is_prime[p]]


def collision_primes(values):
    differences = {y - x for x, y in combinations(values, 2)}
    trial_primes = primes_to(isqrt(max(differences)))
    inert = set()
    for value in differences:
        remainder = value
        for p in trial_primes:
            if p*p > remainder:
                break
            if remainder % p:
                continue
            if p > 3 and p % 4 == 3:
                inert.add(p)
            while remainder % p == 0:
                remainder //= p
        if remainder > 3 and remainder % 4 == 3:
            inert.add(remainder)
    return len(differences), inert


def residue_masks(values, p):
    masks = defaultdict(int)
    for i, s in enumerate(values):
        masks[s % p] |= 1 << i
    return masks


def initialize(values, primes):
    # If the full-set capacity is at most slope*cost, every subset has zero
    # penalty. Noncollision primes have capacity one and cost at least two.
    candidates = []
    for p in sorted(primes):
        if p in CORE:
            continue
        cost = p.bit_length() - 1
        masks = tuple(
            m for m in residue_masks(values, p).values()
            if m.bit_count() * MIN_SLOPE.denominator > cost * MIN_SLOPE.numerator
        )
        if masks:
            candidates.append((cost, masks))
    return candidates


def cost_bound(survivors, candidates):
    # For every lambda, capacity <= lambda*cost + max(0,capacity-lambda*cost).
    # The optimal feasible dual slope is the threshold in fractional knapsack.
    pairs = []
    for cost, masks in candidates:
        capacity = max((mask & survivors).bit_count() for mask in masks)
        if capacity * MIN_SLOPE.denominator > cost * MIN_SLOPE.numerator:
            pairs.append((Fraction(capacity, cost), capacity, cost))
    remaining = survivors.bit_count()
    paid = Fraction(0)
    for ratio, capacity, cost in sorted(pairs, reverse=True):
        if capacity >= remaining:
            return paid + remaining / ratio
        remaining -= capacity
        paid += cost
    return paid + remaining / MIN_SLOPE


def main():
    values = offsets()
    difference_count, primes = collision_primes(values)
    candidates = initialize(values, primes)
    all_bits = (1 << len(values)) - 1
    core_masks = [residue_masks(values, q) for q in CORE]
    worst = None
    for r in range(27):
        # Grant prime 3 for free, except where v3 is exactly zero or two.
        active = sum(
            1 << i for i, s in enumerate(values)
            if (r - s) % 3 or ((r - s) % 9 == 0 and (r - s) % 27)
        )
        for residues in product(*(range(q) for q in CORE)):
            survivors = active
            for j, residue in enumerate(residues):
                survivors &= all_bits ^ core_masks[j].get(residue, 0)
            bound = cost_bound(survivors, candidates)
            result = (bound, (r, *residues), survivors.bit_count())
            if worst is None or result < worst:
                worst = result
    print("offset cutoff:", HEIGHT)
    print("distinct offsets, differences, inert collision primes >3:",
          len(values), difference_count, len(primes))
    print("positive-penalty tail primes before fixing core residues:", len(candidates))
    print("free core (in addition to 3):", CORE)
    print("weakest lower bound on sum of floor(log2(q)) over tail primes:", worst[0])
    print("minimizing core residues and remaining offset count:", worst[1], worst[2])


if __name__ == "__main__":
    main()
