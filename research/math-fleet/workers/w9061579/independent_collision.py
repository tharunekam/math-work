"""Exact low-digit collision counts for the two independently sampled triangular indices."""

from collections import Counter
from fractions import Fraction


def adjacent_low_differences(x, places):
    out = 0
    scale = 1
    for _ in range(places):
        higher, digit = divmod(x, 10)
        out += scale * abs(digit - higher % 10)
        x = higher
        scale *= 10
    return out


def raw_even_indices(k):
    precision = 10**k
    full = 10 * precision
    input_counts = Counter()
    for u in range(full):
        low_input = (u * (2 * u + 1)) % full
        input_counts[adjacent_low_differences(low_input, k)] += 1
    output_counts = Counter((v * (2 * v + 1)) % precision for v in range(precision))
    collisions = sum(count * output_counts[out] for out, count in input_counts.items())
    return collisions, Fraction(collisions, full)


def roots(t, k):
    """Direct root counts suffice at k=2,3, used to initialize the recursion."""
    return sum((z*z - 8*t - 1) % (5**k) == 0 for z in range(5**k))


def weighted_prefixes(last_precision=16):
    from functools import lru_cache

    cached_roots = lru_cache(maxsize=None)(roots)
    prefixes = Counter()
    numerator = 0
    for x in range(1000):
        y = adjacent_low_differences(x, 2)
        weight = cached_roots(x % 125, 3)
        numerator += weight * cached_roots(y % 25, 2)
        if weight and (8*y + 1) % 25 == 0:
            assert (8*x + 1) % 125 != 0
            prefixes[x // 100, (8*y + 1) // 25] += weight
    yield 2, numerator, sum(prefixes.values())
    for k in range(2, last_precision):
        next_prefixes = Counter()
        delta = 0
        old = 5 ** (k // 2)
        for (last, q), weight in prefixes.items():
            for digit in range(10):
                carry = q + (8 << k) * abs(last - digit)
                residue = carry % 5
                if residue == 0:
                    next_prefixes[digit, carry // 5] += weight
                    new = 5 ** ((k + 1) // 2)
                elif k % 2 == 0 and residue in (1, 4):
                    new = 2 * old
                else:
                    new = 0
                delta += weight * (new - old)
        numerator = 10*numerator + delta
        prefixes = next_prefixes
        yield k+1, numerator, sum(prefixes.values())


if __name__ == '__main__':
    prefix_counts = dict((k, (n,w)) for k,n,w in weighted_prefixes())
    for k in range(1, 6):
        count, normalized = raw_even_indices(k)
        if k >= 2:
            assert count == prefix_counts[k][0]
        print(f'k={k} raw_pairs={count} normalized={normalized}')
    k = max(prefix_counts)
    count, mass_numerator = prefix_counts[k]
    normalized = Fraction(count, 10**(k+1))
    error = Fraction(4 * 5**(k//2) * mass_numerator, 10**(k+1))
    print(f'k={k} raw_pairs={count} normalized={normalized} unresolved_weight={mass_numerator}')
    print(f'absolute_tail_bound={error} ({float(error):.12g})')
