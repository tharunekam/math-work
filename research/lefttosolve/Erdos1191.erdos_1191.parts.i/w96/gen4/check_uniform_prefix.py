"""Finite checks of uniform prefix gluing, its counting identity, and residue padding."""

from bisect import bisect_right
from itertools import combinations, combinations_with_replacement


def sidon(marks):
    sums = [a + b for a, b in combinations_with_replacement(marks, 2)]
    return len(set(sums)) == len(sums)


def rulers(limit):
    return [marks for size in range(limit + 2)
            for marks in combinations(range(limit + 1), size) if sidon(marks)]


def check_pair(prefix, source):
    bound = max((1, *prefix))
    width = 2 * bound + 3
    period = 3 * width + 6 * bound
    offset = width + 2 * bound
    image = [period * (x // width) + offset + x % width for x in source]
    old_gaps = {v - u for u, v in combinations(prefix, 2)}
    removed = {v for u, v in combinations(image, 2) if v - u in old_gaps}
    retained = [v for v in image if v not in removed]
    final = [*prefix, *retained]
    assert len(removed) <= len(prefix) * (len(prefix) - 1) // 2
    assert final == sorted(set(final)) and sidon(final)
    last = max((offset, *image)) + period + 1
    positive_prefix = sorted(x for x in prefix if x)
    for x in range(offset, last + 1):
        high, low = divmod(x - offset, period)
        cutoff = width * high + min(low, width - 1)
        expected = bisect_right(positive_prefix, x) + bisect_right(source, cutoff)
        expected -= sum(v <= x for v in removed)
        assert bisect_right(final, x) - (0 in prefix) == expected
    return bool(removed)


if __name__ == "__main__":
    prefixes, sources = rulers(6), rulers(9)
    cut_cases = sum(check_pair(prefix, source) for prefix in prefixes for source in sources)
    assert cut_cases > 0
    padding_checks = 0
    for old in sources:
        if not old:
            continue
        terminal = old[-1]
        for e in range(1, 8):
            prime = next(p for p in (3, 5, 7) if p >= e)
            ruler = [2 * prime * j + j * j % prime for j in range(e)]
            pad = [(4 * terminal + 3) * q + 2 * terminal + 1 for q in ruler]
            assert pad[0] > terminal and pad[-1] <= (16 * e * e + 2) * (terminal + 1)
            assert sidon((*old, *pad))
            padding_checks += 1
    print(f"{len(prefixes) * len(sources)} prefix–source pairs, {cut_cases} required deletion; "
          f"{padding_checks} padding instances passed.")
