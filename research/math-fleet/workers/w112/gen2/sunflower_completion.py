"""Exact private-vertex allocation for the sunflower completion criterion."""
from math import isqrt


def prime_at_least(bound):
    candidate = max(3, bound) | 1
    while any(candidate % divisor == 0 for divisor in range(3, isqrt(candidate) + 1, 2)):
        candidate += 2
    return candidate


def ruler(budget):
    prime = prime_at_least(budget + 1)
    return [2 * prime * j + j * j % prime for j in range(budget + 1)]


def smallest_direct_order(budget):
    offsets = ruler(budget)
    return 2 * offsets[-1] + 1


def check(budget, extra):
    offsets = ruler(budget)
    order = smallest_direct_order(budget) + extra
    if budget == 0 and order < 2:
        order = 2
    directed_differences = [(u-v) % order for u in offsets for v in offsets if u != v]
    assert len(set(directed_differences)) == budget * (budget + 1)
    # Only different translates can intersect; translation invariance leaves
    # exactly order-1 comparisons. The representative in each donor petal is
    # distinct from the core and unique to that petal.
    initial = set(offsets)
    largest = max(len(initial.intersection((i+s) % order for s in offsets)) for i in range(1, order))
    assert largest <= 1
    return order, largest


if __name__ == '__main__':
    for budget in (0, 1, 2, 3, 5, 10, 16, 31, 64):
        print(budget, *(check(budget, extra) for extra in (0, 1, 7)))
