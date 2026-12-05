"""Count nonempty flags in the two comparison posets without enumerating flags."""
from functools import cache
from math import comb

P = (0, 6, 15, 10)


def moore_faces(degree):
    return (0, 3 * degree + 4, 12 * degree + 3, 9 * degree)


def add_scaled(answer, poly, scale=1, shift=0):
    for length, count in enumerate(poly):
        answer[length + shift] += scale * count


@cache
def chains_ending_in_product(a, b):
    """Flag polynomial ending at a given pair of nonempty simplices."""
    total = [0] * (a + b + 1)
    total[1] = 1
    for i in range(1, a + 1):
        for j in range(1, b + 1):
            if (i, j) != (a, b):
                add_scaled(total, chains_ending_in_product(i, j),
                           comb(a, i) * comb(b, j), shift=1)
    return tuple(total)


@cache
def chains_ending_in_interval(rank):
    """Flag polynomial ending at the top of a Boolean interval of given rank."""
    total = [0] * (rank + 2)
    total[1] = 1
    for lower in range(rank):
        add_scaled(total, chains_ending_in_interval(lower), comb(rank, lower), shift=1)
    return tuple(total)


def moore_incidence(source_degree, target_degree, i, k):
    """Count (source i-face, endpoint k-face) with comparable image, in cardinalities."""
    q, remainder = divmod(source_degree, target_degree)
    assert remainder == 0 and 1 <= i <= k <= 3
    e = target_degree
    # The base vertices, the cone tip, and the three base edges have singleton fibers.
    # Every other face has q preimages. Count incidences involving these exceptions.
    special = {(1, 1): 4, (1, 2): 6 + 9 * e, (1, 3): 12 * e,
               (2, 2): 3, (2, 3): 3 * e, (3, 3): 0}
    return q * moore_faces(e)[k] * comb(k, i) - (q - 1) * special[i, k]


def convolution_add(total, first, second, scale):
    for i, a in enumerate(first):
        for j, b in enumerate(second):
            if a and b:
                total[i+j] += scale * a * b


def flag_counts():
    counts = {part: [0] * 9 for part in ("center", "left", "right", "cross_left", "cross_right")}
    for i in range(1, 4):
        add_scaled(counts["right"], chains_ending_in_product(i, 1), moore_faces(3)[i])
        for j in range(1, 4):
            lower = chains_ending_in_product(i, j)
            add_scaled(counts["center"], lower, moore_faces(6)[i] * P[j])
            add_scaled(counts["left"], lower, moore_faces(2)[i] * P[j])
            for k in range(i, 4):
                convolution_add(counts["cross_right"], lower, chains_ending_in_interval(k-i),
                                moore_incidence(6, 3, i, k) * P[j])
                for ell in range(j, 4):
                    convolution_add(counts["cross_left"], lower,
                                    chains_ending_in_interval(k-i+ell-j),
                                    moore_incidence(6, 2, i, k) * P[ell] * comb(ell, j))
    return counts


if __name__ == "__main__":
    counts = flag_counts()
    for part, poly in counts.items():
        print(part, poly[1:7])
    flags = [sum(poly[i] for poly in counts.values()) for i in range(9)]
    assert flags[0] == 0 and flags[1] == 6465 and flags[6] > 0 and flags[7:] == [0, 0]
    euler = sum((-1)**d * flags[d+1] for d in range(8))
    assert euler == 1
    print("f-vector", flags[1:7])
    print("Euler characteristic", euler)
