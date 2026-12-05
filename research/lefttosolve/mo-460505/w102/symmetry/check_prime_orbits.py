"""Enumerate internal line orbits for a cyclic action of order 7, 11, or 19."""
from collections import Counter
from itertools import combinations


def translate_normal_form(triple, prime):
    return min(tuple(sorted((point - origin) % prime for point in triple))
               for origin in triple)


def difference_classes(triple, prime):
    return {min((a - b) % prime, (b - a) % prime)
            for a, b in combinations(triple, 2)}


def affine_normal_form(orbits, prime):
    return min(tuple(sorted(
        translate_normal_form(tuple(multiplier * x for x in t), prime)
        for t in orbits))
        for multiplier in range(1, prime))


def forced_points(prime, orbits, seed):
    lines = [frozenset((x + shift) % prime for x in triple)
             for triple in orbits for shift in range(prime)]
    points = set(seed)
    while True:
        grown = points.union(*(line for line in lines if len(line & points) >= 2))
        if grown == points:
            return points
        points = grown


def check(prime):
    orbits = sorted({translate_normal_form(triple, prime)
                     for triple in combinations(range(prime), 3)
                     if len(difference_classes(triple, prime)) == 3})
    pairs = [(a, b) for a, b in combinations(orbits, 2)
             if difference_classes(a, prime).isdisjoint(difference_classes(b, prime))]
    forms = Counter(affine_normal_form(family, prime)
                    for family in [(a,) for a in orbits] + pairs)
    print(f"p={prime}, valid orbits={len(orbits)}, compatible pairs={len(pairs)}")
    for family, multiplicity in sorted(forms.items()):
        seeds = combinations(range(prime), 3)
        hull_size = max(len(forced_points(prime, family, seed)) for seed in seeds)
        print(f"  {family} multiplicity={multiplicity}, maximum hull={hull_size}")
        if prime in (7, 11) or len(family) == 2 or family == ((0, 1, 3),):
            assert hull_size == prime
        else:
            assert family in [((0, 1, 4),), ((0, 1, 8),)] and hull_size == 6
    return len(orbits), len(pairs)


if __name__ == "__main__":
    assert [check(p) for p in (7, 11, 19)] == [(2, 0), (10, 0), (42, 192)]
