"""Check the physical variance floor against Wästlund (2010), Proposition 13.1.

All arithmetic is exact. The first and second moments here are reconstructed from
the published rectangle sums; neither uses the order-gap covariance proof.
"""
from fractions import Fraction
from math import lcm


def physical_moments(m, n, k):
    cells = [(i, j) for i in range(k) for j in range(k - i)]
    denominators = [(m - i) * (n - j) for i, j in cells]
    scale = lcm(*denominators)
    weights = [scale // d for d in denominators]
    mean = Fraction(sum(weights), scale)
    second_num = 0
    for (i1, j1), w1 in zip(cells, weights):
        for (i2, j2), w2 in zip(cells, weights):
            if i1 <= i2:
                if j2 <= j1:
                    second_num += w1 * w2
                if j1 <= j2 and i2 + j2 < k - 1:
                    second_num += w1 * w2
    second = Fraction(2 * second_num, scale**2)
    normalized_variance = Fraction(m * n, k)**2 * (second - mean**2)
    return mean, second, normalized_variance


def bounds(m, n, k):
    N = m * n
    finite = Fraction(N, k)**2 * sum(Fraction(k - j + 1, N - j + 1)**2
                                      for j in range(1, k + 1))
    return finite, Fraction((k + 1) * (2 * k + 1), 6 * k)


def main():
    rank_one = positive = boards = 0
    for m in range(1, 16):
        for n in range(1, 17):
            for k in range(1, min(m, n) + 1):
                mean, second, variance = physical_moments(m, n, k)
                finite, rank = bounds(m, n, k)
                assert variance >= finite >= rank
                assert (finite == rank) == (k == 1)
                assert (variance == finite) == (k == 1)
                boards += 1
                if k == 1:
                    rank_one += 1
                    assert variance == 1 and mean == Fraction(1, m * n)
                else:
                    positive += 1
    assert physical_moments(2, 2, 2) == (Fraction(5, 4), Fraction(9, 4), Fraction(11, 4))
    assert bounds(2, 2, 2) == (Fraction(13, 9), Fraction(5, 4))
    print(f"Exact finite-board checks: {boards}, including {rank_one} at rank one and {positive} at higher ranks.")
    print("2x2, k=2: unscaled mean 5/4, second moment 9/4; normalized variance 11/4; floors 13/9 and 5/4.")
    print("Sparse fixed-rank check, k=4, square boards (normalized variance, finite floor, rank floor)")
    for side in (4, 16, 64, 256, 1024, 4096):
        var = physical_moments(side, side, 4)[2]
        finite, rank = bounds(side, side, 4)
        assert var > finite > rank
        print(f"n={side}: {float(var):.9f} {float(finite):.9f} {float(rank):.9f}")


if __name__ == "__main__":
    main()
