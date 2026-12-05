"""Finite checks for the bounded-degree row argument. Uses only Python's standard library."""
from itertools import combinations
from math import comb, cos, pi
from random import Random


def profile_value(bits, q, prefix, suffix):
    index = (prefix % q) * q + suffix % q
    return (bits >> index) & 1


def level_size(bits, q, total):
    return sum(profile_value(bits, q, u, total - u) for u in range(q))


def witnesses(bits, q, total):
    right = [u for u in range(q)
             if profile_value(bits, q, u, total - u)
             and profile_value(bits, q, u, total + 1 - u)]
    left = [v for v in range(q)
            if profile_value(bits, q, total - v, v)
            and profile_value(bits, q, total + 1 - v, v)]
    return right, left


def check_level_witnesses():
    levels = 0
    for q in (2, 3, 4):
        for bits in range(1 << (q * q)):
            for total in range(q):
                if level_size(bits, q, total) + level_size(bits, q, total + 1) > q:
                    right, left = witnesses(bits, q, total)
                    assert right and left
                    levels += 1
    return levels


def row_at(x, bits, q, axis):
    prefix = (x & ((1 << axis) - 1)).bit_count()
    suffix = (x >> (axis + 1)).bit_count()
    return profile_value(bits, q, prefix, suffix)


def check_faces(rng):
    faces = 0
    for q in (2, 3, 4, 5, 8):
        i = q - 1
        j = 2 * q - 1
        for _ in range(1000):
            first, second = (rng.getrandbits(q * q) for _ in range(2))
            total = rng.randrange(q)
            if any(level_size(bits, q, total) + level_size(bits, q, total + 1) <= q
                   for bits in (first, second)):
                continue
            u = witnesses(first, q, total)[0][0]
            v = witnesses(second, q, total)[1][0]
            middle = (total - u - v) % q
            base = ((1 << u) - 1) | (((1 << middle) - 1) << (i + 1))
            base |= ((1 << v) - 1) << (j + 1)
            assert row_at(base, first, q, i) and row_at(base ^ (1 << j), first, q, i)
            assert row_at(base, second, q, j) and row_at(base ^ (1 << i), second, q, j)
            faces += 1
    return faces


def check_degree_reduction(rng):
    checks = 0
    n, selected_size = 9, 6
    for k in range(1, 6):
        q = 1 << k.bit_length()
        for _ in range(12):
            selected = sorted(rng.sample(range(n), selected_size))
            mask = sum(1 << j for j in selected)
            outside = rng.getrandbits(n) & ~mask
            colors = [rng.randrange(2) for _ in range(k + 1)]
            for pos, axis in enumerate(selected):
                profile = rng.getrandbits(q * q)
                monomials = []
                outsiders = []
                candidates = [j for j in range(n) if j != axis]
                for size in range(k + 1):
                    for cols in combinations(candidates, size):
                        mono = sum(1 << j for j in cols)
                        is_top = size == k and mono & ~mask == 0
                        coef = colors[sum(j < axis for j in cols)] if is_top else rng.randrange(2)
                        if coef:
                            monomials.append(mono)
                            if not is_top:
                                outsiders.append(mono)
                # Freeze and cancel the surviving terms in characteristic two.
                residual = set()
                for mono in outsiders:
                    if mono & ~mask & ~outside:
                        continue
                    term = mono & mask
                    residual.symmetric_difference_update((term,))
                assert all(term.bit_count() < k for term in residual)
                for y in range(1 << selected_size):
                    x = outside | sum(((y >> h) & 1) << j for h, j in enumerate(selected))
                    original = row_at(x, profile, q, axis)
                    original ^= sum((mono & x) == mono for mono in monomials) % 2
                    left = (y & ((1 << pos) - 1)).bit_count()
                    right = (y >> (pos + 1)).bit_count()
                    prefix = left + (outside & ((1 << axis) - 1)).bit_count()
                    suffix = right + (outside >> (axis + 1)).bit_count()
                    reduced = profile_value(profile, q, prefix, suffix)
                    reduced ^= sum(colors[a] * comb(left % q, a) * comb(right % q, k - a)
                                   for a in range(k + 1)) % 2
                    reduced ^= sum((term & x) == term for term in residual) % 2
                    assert reduced == original
                    checks += 1
    return checks


def check_residues():
    periods = 0
    for q in (2, 4, 8, 16):
        for w in range(80):
            for j in range(q):
                assert (comb(w + q, j) - comb(w, j)) % 2 == 0
                periods += 1
    variation = 0
    for q in range(2, 17):
        for t in range(1, 61):
            counts = [sum(comb(t, w) for w in range(a, t + 1, q)) for a in range(q)]
            distance = sum(abs(q * count - (1 << t)) for count in counts) / (2 * q * (1 << t))
            assert distance <= (q - 1) * cos(pi / q) ** t / 2 + 1e-12
            variation += 1
    return periods, variation


if __name__ == "__main__":
    rng = Random(58086)
    print("positive levels in exhaustively checked profiles:", check_level_witnesses())
    print("compatible separated faces checked edge by edge:", check_faces(rng))
    print("frozen polynomial/ordered-profile vertex evaluations:", check_degree_reduction(rng))
    periods, variation = check_residues()
    print("binomial coefficient period identities:", periods)
    print("modular binomial variation bounds:", variation)
