"""Exact exhaustive tests of diagonal exposure bounds on arbitrary finite row patterns."""
from itertools import combinations, product
from math import prod


def partitions(n, size):
    # Represent each labelling by the subset of sites hit by each colour.
    for labels in product(range(size), repeat=n):
        rows = [0] * size
        for i, colour in enumerate(labels):
            rows[colour] |= 1 << i
        yield rows


def audit(n, sizes):
    profile_count = 0
    strict_coverage = 0
    for maps in product(*(partitions(n, p) for p in sizes)):
        L = max(1, max(mask.bit_count() for row in maps for mask in row))
        cover = 0
        sum_weight = 0
        for row_tuple in product(*maps):
            union = 0
            weight = 1
            for mask in row_tuple:
                weight *= L + mask.bit_count()
                union |= mask
            sum_weight += weight
            if union.bit_count() == n:
                cover += 1
                assert (2*L)**n * weight >= (2*L+1)**n * L**len(sizes)
        psum = prod(p*L+n for p in sizes)
        assert sum_weight == psum
        assert cover*(2*L+1)**n * L**len(sizes) <= (2*L)**n * psum
        assert 2**n * L**(len(sizes)*L) * cover**L <= psum**L
        strict_coverage += int(0 < cover < prod(sizes))
        profile_count += 1
    print(f'm={n}, alphabet sizes={sizes}: {profile_count} arbitrary row '
          f'profiles; {strict_coverage} nontrivial cover events')


if __name__ == '__main__':
    for case in ((0, (2, 3)), (1, (2, 3, 4)), (2, (2, 3, 4)),
                 (3, (3, 3, 3)), (4, (2, 3))):
        audit(*case)
