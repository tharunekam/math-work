"""Exhaustive finite checks for the automatic B_h[g] counting proof."""
from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from math import factorial, lcm
import json


def check_tracks(h, tracks, b):
    """enumerate every unordered h-multiset on h choices for each track."""
    block_base = b
    while block_base <= h:
        block_base *= b
    values = [sum(block_base ** (axis + tracks * digit)
                  for axis, digit in enumerate(coords))
              for coords in product(range(h), repeat=tracks)]
    counts = Counter(sum(parts) for parts in combinations_with_replacement(values, h))
    expected = factorial(h) ** (tracks - 1)
    assert max(counts.values()) == expected
    return dict(h=h, tracks=tracks, base=b, values=len(values),
                representations=sum(counts.values()), sums=len(counts),
                maximum=max(counts.values()))


def check_cycles(h, cycles):
    """Use actual, unequal-length strings with visible transition separators."""
    words = ("2", "34", "223", "4343")[:cycles]
    lengths = list(map(len, words))
    stride = lcm(*lengths)
    entries = {}
    for labels in product(range(h), repeat=cycles):
        word = "1"
        for i, (loop, length) in enumerate(zip(words, lengths)):
            following = labels[i + 1] if i + 1 < cycles else 0
            turns = stride * (h + labels[i] - following) // length
            word += loop * turns + "0"
        entries[labels] = int(word, 5)
    assert len(set(entries.values())) == h ** cycles
    zero = (0,) * cycles
    for labels, value in entries.items():
        predicted = entries[zero]
        for axis, label in enumerate(labels):
            unit = tuple(label if i == axis else 0 for i in range(cycles))
            predicted += entries[unit] - entries[zero]
        assert predicted == value
    target = sum(entries[(t,) * cycles] for t in range(h))
    seen = set()
    for perm in product(permutations(range(h)), repeat=cycles - 1):
        parts = tuple(sorted(entries[(t,) + tuple(p[t] for p in perm)] for t in range(h)))
        assert sum(parts) == target and parts not in seen
        seen.add(parts)
    assert len(seen) == factorial(h) ** (cycles - 1)
    return dict(h=h, cycle_lengths=lengths, distinct_values=len(entries),
                same_sum_decompositions=len(seen))


if __name__ == "__main__":
    tracks = [(2, 5, 2), (3, 3, 2), (3, 4, 5), (4, 3, 2)]
    cycles = [(2, 4), (3, 4), (4, 3), (5, 2)]
    print(json.dumps({"carry_free": [check_tracks(*case) for case in tracks],
                      "pumped_words": [check_cycles(*case) for case in cycles]},
                     indent=2))
