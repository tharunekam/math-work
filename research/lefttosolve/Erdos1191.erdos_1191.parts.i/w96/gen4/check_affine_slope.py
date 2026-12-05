from itertools import combinations, combinations_with_replacement


def sidon(marks):
    sums = [a + b for a, b in combinations_with_replacement(sorted(set(marks)), 2)]
    return len(sums) == len(set(sums))


def subsets(points, max_size):
    for size in range(max_size + 1):
        yield from combinations(points, size)


def least_slope(prefix):
    q = len(prefix) + 1
    while len({a % q for a in prefix}) != len(prefix):
        q += 1
    return q


def joined(prefix, source, slope, offset):
    return set(prefix).union(slope * a + offset for a in source)


def main():
    assert [least_slope(prefix) for prefix in [(), (0,), (0, 6), (0, 1, 4)]] == [1, 2, 4, 5]
    sources = [source for source in subsets(range(7), 4) if sidon(source)]
    prefixes = [prefix for prefix in subsets(range(8), 8) if sidon(prefix)]
    good_cases = bad_cases = comparisons = 0
    for prefix in prefixes:
        bound = max(prefix, default=0)
        for slope in range(1, 12):
            residues = {a % slope for a in prefix}
            for offset in range(2 * bound + 1, 2 * bound + 1 + slope):
                prediction = len(residues) == len(prefix) and offset % slope not in residues
                witness = any(
                    not sidon(joined(prefix, (0, d), slope, offset))
                    for d in range(1, offset // slope + 2)
                )
                assert prediction != witness, (prefix, slope, offset)
                if prediction:
                    good_cases += 1
                    for source in sources:
                        assert sidon(joined(prefix, source, slope, offset))
                        comparisons += 1
                else:
                    bad_cases += 1
    print(f"{len(prefixes)} prefixes, {good_cases} admissible offsets, "
          f"{bad_cases} two-mark counterexamples, {comparisons} Sidon unions checked")


if __name__ == "__main__":
    main()
