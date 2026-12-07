"""Exact physical bisection profile of the weighted theta(2,3,3) graph."""
from fractions import Fraction as F
from itertools import product
import json

ZERO, ONE, HALF, SIXTH = F(0), F(1), F(1, 2), F(1, 6)
edges = [(i, (i + 1) % 6) for i in range(6)] + [(0, 6), (3, 6)]
weights = [(SIXTH, HALF if i % 3 == 0 else -HALF) for i in range(6)] + [(ZERO, ONE)]


def product_coeff(x, y):
    return (x[0] * y[0], x[0] * y[1] + x[1] * y[0], x[1] * y[1])


def nonnegative_interval(poly, left, right):
    a, b, c = poly
    tests = [left, right]
    if c > 0 and left < -b / (2 * c) < right:
        tests.append(-b / (2 * c))
    assert all(a + q * (b + c * q) >= 0 for q in tests), (poly, tests)
    return len(tests) - 2


def feasible(left, right, residual, weight):
    for a, b in (residual, (weight[0] - residual[0], weight[1] - residual[1])):
        if b > 0:
            left = max(left, -a / b)
        elif b < 0:
            right = min(right, -a / b)
        elif a < 0:
            return None
    return (left, right) if left <= right else None


def check():
    # A physical half has a minimum with at most one split site.
    a = weights[0]
    cases = [(ZERO, F(1, 9), (0, HALF)), (F(1, 9), SIXTH, (SIXTH, -1)),
             (SIXTH, F(1, 3), (0, 0))]
    polynomial_checks = interior_extrema = vertices = 0
    for split in range(7):
        others = [i for i in range(7) if i != split]
        for bits in product(range(2), repeat=6):
            x = [(ZERO, ZERO)] * 7
            for i, bit in zip(others, bits):
                if bit:
                    x[i] = weights[i]
            x[split] = (HALF - sum(v[0] for v in x), -sum(v[1] for v in x))
            costs = [product_coeff(x[i], x[j]) for i, j in edges]
            cost = tuple(sum(t) for t in zip(*costs))
            vertices += 1
            for l, r, m in cases:
                domain = feasible(l, r, x[split], weights[split])
                if domain is None:
                    continue
                target = product_coeff(a, m)
                interior_extrema += nonnegative_interval(tuple(t - v for t, v in zip(cost, target)), *domain)
                polynomial_checks += 1

    # Every closed six-step walk in the five-cycle has at most one
    # physically bridgeable opposite pair.
    histogram = [0] * 4
    for steps in product((-1, 1), repeat=6):
        if sum(steps) % 5:
            continue
        bridgeable = sum(abs(sum(steps[i:i + 3])) == 3 for i in range(3))
        histogram[bridgeable] += 1
    assert histogram == [14, 6, 0, 0]
    return dict(half_vertices=vertices, feasible_piece_checks=polynomial_checks,
                quadratic_interior_tests=interior_extrema, closed_walk_counts=histogram,
                peak='1/81', outside_mass_at_peak='1/9')


if __name__ == '__main__':
    print(json.dumps(check(), sort_keys=True))
