"""Check a finite horizon for the exact Erdős 39 polynomial-envelope block target."""

from itertools import combinations
from math import comb, isqrt


def target_size(j):
    length = 1 << j
    weight = (j + 2) ** 4
    size = 1 + isqrt((length - 1) // weight)
    assert (size - 1) ** 2 * weight < length <= size ** 2 * weight
    return size


def scan_bound(chosen, previous_differences):
    return (chosen + chosen * previous_differences
            + comb(chosen, 2) + comb(chosen, 3))


def horizon():
    previous_differences = 0
    rows = []
    j = 0
    while True:
        length = 1 << j
        size = target_size(j)
        bound = scan_bound(size - 1, previous_differences)
        rows.append((j, size, previous_differences, bound, length))
        if bound >= length:
            return rows
        previous_differences += comb(size, 2)
        j += 1


def check_small_scans():
    """Exercise actual greedy decisions, including an earlier-scale collision."""
    for length in range(1, 33):
        for forbidden in (set(), {1, 2}, {2, 5, 6}, {1, 6, 10, 12}):
            block = []
            differences = set()
            for x in range(length):
                new = {x - a for a in block}
                if new.isdisjoint(differences) and new.isdisjoint(forbidden):
                    block.append(x)
                    differences.update(new)
            assert len(differences) == comb(len(block), 2)
            assert differences.isdisjoint(forbidden)
            assert scan_bound(len(block), len(forbidden)) >= length
            prior_obstructions = {a + d for a in block for d in forbidden}
            repeats = {2 * b - a for a, b in combinations(block, 2)}
            triples = {b + c - a for a, b, c in combinations(block, 3)}
            assert set(range(length)) <= set(block) | prior_obstructions | repeats | triples


if __name__ == "__main__":
    check_small_scans()
    rows = horizon()
    print("j\tk_j\tprior_differences\tbound_for_k_j_minus_1\tinterval_length")
    for row in rows[-3:]:
        print(*row, sep="\t")
    print(f"All sufficient inequalities hold at scales 0 through {rows[-1][0] - 1}.")
    print(f"First failure of the estimate occurs at scale {rows[-1][0]}.")
