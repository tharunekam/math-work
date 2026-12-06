"""Exact six-divisor obstructions below n=19. The large-width theorem bounds W < 2n."""
from itertools import combinations
from math import gcd, lcm


def compatible_selection(choices, start=0, selected=()):
    if len(selected) == 6:
        return selected
    for index in range(start, len(choices)):
        if len(selected) + len(choices) - index < 6:
            break
        divisor, phases = choices[index]
        for phase in phases:
            # Pairwise consistency is necessary and sufficient for a system of
            # congruences with possibly noncoprime moduli.
            if all((phase - r) % gcd(divisor, d) == 0 for d, r in selected):
                result = compatible_selection(choices, index + 1, selected + ((divisor, phase),))
                if result is not None:
                    return result
    return None


def obstruction(n, width):
    if width < 5:
        return 0, tuple(range(1, 7))
    row_masks = {}
    for d in range(1, n+1):
        row_masks[d] = [sum(1 << (t-1) for t in range(1, width+1) if (r+t) % d == 0) for r in range(d)]
    bits = [1 << t for t in range(width)]
    for five in combinations(bits, 5):
        missing = ~sum(five)
        choices = []
        for d in range(n, 0, -1):
            if len(choices) + d < 6:
                break
            phases = [r for r, mask in enumerate(row_masks[d]) if mask & missing == 0]
            if phases:
                choices.append((d, phases))
        if len(choices) < 6:
            continue
        family = compatible_selection(choices)
        if family is not None:
            m, period = 0, 1
            for d, r in family:
                while m % d != r:
                    m += period
                period = lcm(period, d)
            divisors = tuple(d for d, _ in family)
            assert sum(any((m+t) % d == 0 for d in divisors) for t in range(1, width+1)) < 6
            return m, divisors
    return None


def maximum_width(n):
    lo, hi = 0, 2*n
    while lo+1 < hi:
        mid = (lo+hi)//2
        if obstruction(n, mid) is None:
            hi = mid
        else:
            lo = mid
    return lo, obstruction(n, lo)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(); parser.add_argument('n', type=int, choices=range(6, 19)); n = parser.parse_args().n
    width, (offset, divisors) = maximum_width(n)
    print(f'n={n} width={width} m={offset} divisors={divisors}')
