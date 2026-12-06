"""Exact small checks for the valuation branching capacity and the scale-29 obstruction."""

from math import isqrt, prod


def profile(base, points):
    levels = 0
    for i, a in enumerate(points):
        for b in points[:i]:
            difference = a - b
            exponent = 0
            while difference % base == 0:
                difference //= base
                exponent += 1
            levels |= 1 << exponent
    return levels


def bound(base, width):
    power = 1
    while power * base < width:
        power *= base
    return power * ((width + power - 1) // power)


def check_disjoint_families(base, width):
    # Translation preserves every positive difference, so all blocks can be sampled in [0,width).
    best_size = {}
    for selection in range(1, 1 << width):
        points = [i for i in range(width) if selection >> i & 1]
        active = profile(base, points)
        best_size[active] = max(best_size.get(active, 0), len(points))
    states = {0: 1}
    for active, size in best_size.items():
        if not active:
            assert size == 1
            continue
        for used, value in list(states.items()):
            if not used & active:
                together = used | active
                states[together] = max(states.get(together, 0), value * size)
    maximum = max(states.values())
    assert maximum <= bound(base, width) < 2 * width
    return sum(1 for _ in range(1, 1 << width))


def minimum_quota(j):
    k = 1 + isqrt(((1 << j) - 1) // (j + 2) ** 4)
    assert (k - 1) ** 2 * (j + 2) ** 4 < 1 << j <= k**2 * (j + 2) ** 4
    return k


if __name__ == '__main__':
    checked = sum(check_disjoint_families(p, width)
                  for width in range(2, 13) for p in range(2, 17))
    quotas = [minimum_quota(j) for j in range(15, 30)]
    assert prod(quotas) == 5_898_816_000 > 1 << 30
    assert all(j <= 2 * i for i in range(15, 30) for j in range(i + 1, 30))
    print(f'Exhausted {checked:,} nonempty subsets over 165 width/base pairs.')
    print(f'Scales 15 through 29 need product {prod(quotas):,}; uniform capacity < {1 << 30:,}.')
