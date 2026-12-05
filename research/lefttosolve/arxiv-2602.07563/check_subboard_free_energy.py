"""Check the subboard comparison using the exact physical first-event recursion."""
from fractions import Fraction
from functools import lru_cache
from math import comb
from sys import version_info


@lru_cache(None)
def transform(k, m, n, z):
    """Use unscaled z in F(z) = E exp(z C)."""
    @lru_cache(None)
    def visit(stage, active):
        horizon = m - stage
        if not horizon and not active:
            return Fraction(1)
        following = visit(stage + 1, active + 1) if stage < k else Fraction(1)
        death = active * visit(stage, active - 1) if active else 0
        denominator = horizon + active * (1 - z / (n - k + stage))
        return (horizon * following + death) / denominator

    return visit(1, 1)


def main():
    count = 0
    transpose_count = 0
    rank_one = 0
    for k in range(1, 7):
        for z in (Fraction(0), Fraction(-1, 8), Fraction(-k, 2), Fraction(-2 * k)):
            for m in range(k, k + 5):
                for n in range(k, k + 5):
                    large = transform(k, m, n, z)
                    assert large == transform(k, n, m, z)
                    transpose_count += 1
                    if k == 1:
                        assert large == m*n / (m*n - z)
                        rank_one += 1
                    for m_small in range(k, m + 1):
                        for n_small in range(k, n + 1):
                            small = transform(k, m_small, n_small, z)
                            containment = Fraction(comb(m_small, k) * comb(n_small, k),
                                                   comb(m, k) * comb(n, k))
                            assert containment * large <= small <= large
                            count += 1
    print(f"Python {version_info.major}.{version_info.minor}.{version_info.micro}, exact fractions")
    print(f"{count} two-dimensional physical subboard comparisons passed")
    print(f"{transpose_count} transposition and {rank_one} rank-one identities passed")


if __name__ == "__main__":
    main()
