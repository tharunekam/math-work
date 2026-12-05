"""Constant-size sampler and exact regression for a rectangular rank-three assignment.

The distributional representation is exact. sample() uses the caller's Python
random generator and floating-point exponential variates for numerical use.
"""

from fractions import Fraction
from itertools import product
from math import prod
import random


def _check_board(m, n):
    if not isinstance(m, int) or not isinstance(n, int) or min(m, n) < 3:
        raise ValueError("rank three requires integer dimensions at least three")


def sample(m, n, rng):
    """Sample the minimum rank-three assignment cost using at most six exponentials."""
    _check_board(m, n)
    area = m * n
    first = rng.randrange(3) == 0
    second = rng.randrange(2)
    if first:
        third = second if rng.randrange(2 * area) < area - 3 else 1 - second
    else:
        third = rng.randrange(2)
    rates = [(m-2)*n, (m-1)*(n-1), m*(n-2)]
    if first:
        rates.append(area / 3)
    if second:
        rates.append((m-1)*n / 2)
    if third:
        rates.append(m*(n-1) / 2)
    return sum(rng.expovariate(rate) for rate in rates)


def masks(area):
    for first, second, third in product(range(2), repeat=3):
        if not first:
            probability = Fraction(1, 6)
        elif second == third:
            probability = Fraction(area-3, 12*area)
        else:
            probability = Fraction(area+3, 12*area)
        yield (first, second, third), probability


def rates(m, n):
    return (
        ((m-2)*n, (m-1)*(n-1), m*(n-2)),
        (Fraction(m*n, 3), Fraction((m-1)*n, 2), Fraction(m*(n-1), 2)),
    )


def mixture(m, n, s):
    fixed, optional = rates(m, n)
    transform = mean = second = 0
    for mask, probability in masks(m*n):
        active = list(fixed) + [rate for rate, take in zip(optional, mask) if take]
        conditional_mean = sum(Fraction(1, rate) for rate in active)
        conditional_var = sum(Fraction(1, rate)**2 for rate in active)
        transform += probability * prod(Fraction(rate, rate+s) for rate in active)
        mean += probability * conditional_mean
        second += probability * (conditional_var + conditional_mean**2)
    return transform, mean, second


def exact_recurrence(m, n, s):
    """Wästlund (2026), equation (41), in original physical coordinates t=-s."""
    t = -s
    table = {(0, 0): Fraction(1)}
    for i in range(1, 4):
        for j in range(i+1):
            value = table[i-1, j] / (m-j) if j<i else Fraction(0)
            value += table.get((i-1, j-1), Fraction(0))
            value += (i-j+1) * t * table.get((i, j-1), Fraction(0)) / (n-3+i)
            normalizer = 1-Fraction((i-j)*t, (m-j)*(n-3+i)) if j<i else 1
            table[i,j] = value / normalizer
    return table[3,3]


def published_moments(m, n):
    """Wästlund (2010), Proposition 13.1, using rational rectangle sums."""
    cells = [(i,j,Fraction(1,(m-i)*(n-j))) for i in range(3) for j in range(3-i)]
    mean = sum(val for i,j,val in cells)
    second = 2 * sum(a*b*((i<=k and l<=j)+(i<=k and j<=l and k+l<2))
                     for i,j,a in cells for k,l,b in cells)
    return mean, second


def main():
    boards = [(m, n) for m in range(3, 22) for n in range(3, 24)]
    boards.extend([(3, 10**9), (10**9, 3), (10**9, 10**9+7)])
    arguments = [Fraction(0), Fraction(1, 7), Fraction(3), Fraction(77, 4), Fraction(999)]
    for m, n in boards:
        weights = dict(masks(m*n))
        assert sum(weights.values()) == 1 and min(weights.values()) > 0
        assert weights[0,0,0] == Fraction(1, 6)
        fixed, optional = rates(m, n)
        assert Fraction(m*n*(m-1)*n*m*(n-1), 2) / prod(optional) == 6
        expected_mean, expected_second = published_moments(m, n)
        for s in arguments:
            transform, mean, second = mixture(m, n, s)
            assert transform == exact_recurrence(m, n, s), (m,n,s)
            assert (mean,second) == (expected_mean,expected_second), (m,n)
        assert sample(m, n, random.Random(m*n)) > 0
    print(f'{len(boards)} exact boards, {len(boards)*len(arguments)} rational Laplace comparisons')
    print('Two exact physical moments matched at every board; eight mask weights positive and normalized.')
    print('Zero-excess atom = 1/6 and the total residual Levy mass is log(6) on every board.')


if __name__ == "__main__":
    main()
