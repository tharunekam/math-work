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


if __name__ == "__main__":
    print("Family/step/window cases:", exhaustive_check())
    print("Counts, minimum window pairs, capacity, total unweighted pairs:", fixed_profile())
