"""Check the 56 possible balanced supports that omit 79.

The search relaxes each row used at a single site to an unrestricted
one-site coupon. An empty relaxed search implies an empty original search.
Run with Python 3.10 or newer. All position sets are exact integer bit masks.
"""

from itertools import combinations, product

WIDTH = 117
FULL = (1 << WIDTH) - 1
CORE = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 73, 89, 101)
OPTIONAL = (67, 71, 83, 97, 103, 107, 109, 113)


def classes(prime):
    return tuple(sum(1 << (n - 1) for n in range(residue or prime, WIDTH + 1, prime))
                 for residue in range(prime))


MASKS = {prime: classes(prime) for prime in CORE + OPTIONAL}


def possible(sites, rows, coupons):
    debt = sites.bit_count() - len(rows) - coupons
    if debt <= 0:
        return True
    gain = 0
    choices = []
    for prime, masks in rows:
        hits = sorted(((count, mask) for mask in masks
                       if (count := (mask & sites).bit_count()) > 1), reverse=True)
        if hits:
            score = (hits[0][0] - 1) ** 2 / len(hits)
            choices.append((score, prime, hits))
            gain += hits[0][0] - 1
        else:
            coupons += 1
    if gain < debt:
        return False
    _, prime, hits = max(choices, key=lambda row: row[0])
    remaining = [(p, [mask for _, mask in alternatives])
                 for _, p, alternatives in choices if p != prime]
    other_gain = gain - (hits[0][0] - 1)
    for count, mask in hits:
        if other_gain + count - 1 < debt:
            break
        if possible(sites & ~mask, remaining, coupons):
            return True
    return other_gain >= debt and possible(sites, remaining, coupons + 1)


def exclude(extra):
    large = sorted(p for p in CORE + extra if p > 89)
    small = sorted(p for p in CORE + extra if p <= 89)
    for residues in product(*(range(1, WIDTH - p + 1) for p in large)):
        exclusive = 0
        for p, residue in zip(large, residues):
            exclusive |= MASKS[p][residue]
        if exclusive.bit_count() != 2 * len(large):
            continue
        eligible = [(p, [mask for mask in MASKS[p] if not mask & exclusive]) for p in small]
        if any(not masks for _, masks in eligible):
            continue
        for a, b, c in product(*(masks for _, masks in eligible[:3])):
            if possible(FULL & ~(exclusive | a | b | c), eligible[3:], 0):
                raise AssertionError(f"relaxed cover on {extra} with large classes {residues}")


if __name__ == "__main__":
    count = 0
    for supplement in combinations(OPTIONAL, 3):
        exclude(supplement)
        count += 1
    assert count == 56
    print("All 56 balanced supports omitting 79 excluded.")
