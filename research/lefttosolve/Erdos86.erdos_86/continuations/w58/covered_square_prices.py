"""Exhaust the Q3 covered class and verify the signed product on every Q16 square."""
from array import array
from collections import Counter
from itertools import combinations


def stars_from_mask(n, mask):
    return [sum(((mask >> (i*(1 << (n-1)) + (v % (1 << i))
                           + ((v >> (i+1)) << i))) & 1) << i for i in range(n))
            for v in range(1 << n)]


def face_counts(n, stars):
    result = Counter()
    opposite = 0
    for i, j in combinations(range(n), 2):
        a, b = 1 << i, 1 << j
        for v in range(1 << n):
            if v & (a | b):
                continue
            along_i = bool(stars[v] & a) + bool(stars[v | b] & a)
            along_j = bool(stars[v] & b) + bool(stars[v | a] & b)
            result[along_i+along_j] += 1
            opposite += (along_i, along_j) in ((0, 2), (2, 0))
    return result, opposite


def check_three():
    n = 3
    free = covered = 0
    for mask in range(1 << 12):
        stars = stars_from_mask(n, mask)
        faces, opposite = face_counts(n, stars)
        if faces[4]:
            continue
        free += 1
        signed_sum = sum(2*s.bit_count()-n for s in stars)
        for r in (-3, 0, 2, 4):
            residual = sum((2*s.bit_count()-n-r)**2 for s in stars)
            assert residual == (1 << n)*(n+r*r) - 2*r*signed_sum + 8*(faces[0]-opposite)
        for r in (2, 4):
            assert 2*r*signed_sum <= (n+r*r-1)*(1 << n) + 8*(faces[0]-opposite)
        if not faces[0]:
            covered += 1
            axis_bias = [sum(1 if s & 1 << i else -1 for s in stars) for i in range(n)]
            assert sum(max(0, bias)**2 for bias in axis_bias) <= (1 << n)**2
    print(f"Q3: signed residual identities and parity tangents on {free} square-free graphs; "
          f"directional square-sum bound on all {covered} covered graphs")


def check_product():
    seed = stars_from_mask(4, 0xe7dbe77e)
    assert all(star.bit_count() == 3 for star in seed)
    assert face_counts(4, seed) == ({3: 24}, 0)
    stars = array('H')
    for v in range(1 << 16):
        blocks = [(v >> (4*i)) & 15 for i in range(4)]
        outer = sum((x.bit_count() % 2) << i for i, x in enumerate(blocks))
        row = sum((seed[x] if seed[outer] & 1 << i else 15 ^ seed[x]) << (4*i)
                  for i, x in enumerate(blocks))
        stars.append(row)
    assert all(s.bit_count() == 10 for s in stars)
    for i in range(16):
        a = 1 << i
        assert all((s & a) == (stars[v ^ a] & a) for v, s in enumerate(stars))
        assert sum(bool(s & a) for v, s in enumerate(stars) if not v & a) == 20480
    faces, opposite = face_counts(16, stars)
    assert faces == {1: 491520, 3: 1474560} and opposite == 0
    print("Q16: 65536 vertices of degree 10, 327680 edges, 20480 per direction; "
          "all 1966080 squares checked, 491520 singleton and 1474560 three-edge squares")


if __name__ == "__main__":
    check_three()
    check_product()
