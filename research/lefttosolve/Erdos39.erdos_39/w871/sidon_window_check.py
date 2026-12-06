from itertools import combinations, product
from math import comb, isqrt


def balanced_cost(slots, total):
    base, extra = divmod(total, slots)
    return slots * comb(base, 2) + base * extra


def distinct_differences(points):
    return [b - a for a, b in combinations(points, 2)]


def window_cost(length, points, step, width):
    observed = 0
    minimum = 0
    for residue in range(min(length, step)):
        size = (length - 1 - residue) // step + 1
        occupied = [x // step for x in points if x % step == residue]
        minimum += balanced_cost(size + width - 1, width * len(occupied))
        for left in range(1 - width, size):
            count = sum(left <= x < left + width for x in occupied)
            observed += comb(count, 2)
    return minimum, observed


def exhaustive_check():
    lengths = (4, 5, 6)
    choices = []
    for length in lengths:
        options = []
        for size in range(length + 1):
            for points in combinations(range(length), size):
                differences = distinct_differences(points)
                if len(set(differences)) == len(differences):
                    options.append((points, set(differences)))
        choices.append(options)

    cases = 0
    for family in product(*choices):
        differences = [entry[1] for entry in family]
        if any(a & b for a, b in combinations(differences, 2)):
            continue
        for step in (1, 2, 3):
            for width in range(1, 7):
                low = actual = 0
                for length, (points, _) in zip(lengths, family):
                    block_low, block_actual = window_cost(length, points, step, width)
                    low += block_low
                    actual += block_actual
                weighted = sum(
                    max(0, width - d // step)
                    for ds in differences for d in ds if d % step == 0
                )
                assert low <= actual == weighted <= comb(width, 2)
                cases += 1
    return cases


def fixed_profile():
    width = 2**11
    lengths = [2**j for j in range(13, 21)]
    counts = [isqrt(length) // 2 for length in lengths]
    for length, count, prime in zip(lengths, counts, (47, 67, 97, 131, 181, 257, 367, 521)):
        assert all(prime % divisor for divisor in range(2, isqrt(prime) + 1))
        assert count <= prime and 2 * prime**2 <= length
        block = [2 * prime * x + (x * x % prime) for x in range(count)]
        assert max(block) < length
        assert len(set(distinct_differences(block))) == comb(count, 2)
    cost = sum(balanced_cost(length + width - 1, width * count)
               for length, count in zip(lengths, counts))
    capacity = comb(width, 2)
    all_pairs = sum(comb(n, 2) for n in counts)
    assert (cost, capacity, all_pairs, lengths[-1] - 1) == (
        2367587, 2096128, 260226, 1048575)
    assert all_pairs <= lengths[-1] - 1 and cost > capacity
    return counts, cost, capacity, all_pairs


def check_band(m, p):
    assert 2**m < p < 2**(m + 1)
    assert all(p % d for d in range(2, isqrt(p) + 1))
    exponents = range(2*m - 4*(m.bit_length() - 1) + 6, 2*m + 1)
    smallest = None
    for j in exponents:
        length = 2**j
        lo = (length + 2*p - 1) // (2*p)
        hi = (2*length - p) // (2*p)
        count = hi - lo + 1
        assert 0 <= lo <= hi < p
        assert length <= 2*p*lo + (lo*lo % p)
        assert 2*p*hi + (hi*hi % p) < 2*length
        assert count >= 2**(j-m-3)
        assert length <= count**2 * (j+2)**4
        if smallest is None:
            smallest = count
    return len(exponents), smallest


def first_impossible_separated_switch():
    def required(j):
        return isqrt((2**j - 1) // (j + 2)**4) + 1

    for j in range(1, 82):
        a, b = required(j - 1), required(j)
        minimum_span = (comb(a, 2) + 1) * (b - 1)
        if minimum_span >= 2**j:
            assert (j, a, b, minimum_span) == (
                81, 163520469, 225714075, 3017677949289396997359278)
            assert 6561 * 2**j > 160000 * (j+1)**8 * (j+2)**4
            assert 2 * 82**12 > 83**12
            return j, minimum_span
    raise AssertionError("expected a failed separated switch")


if __name__ == "__main__":
    print("Family/step/window cases:", exhaustive_check())
    print("Counts, minimum window pairs, capacity, total unweighted pairs:", fixed_profile())
    print("Certified scales and first block's lower count:", check_band(16, 65537))
    print("First impossible diameter-separated switch:", first_impossible_separated_switch())
