"""Reproduce the witness and verify every possible extension of the interval."""
from itertools import combinations


def positive_gaps(marks):
    return tuple(b - a for a, b in combinations(sorted(marks), 2))


def sidon(marks):
    gaps = positive_gaps(marks)
    return len(gaps) == len(set(gaps))


prefix = (1, 2, 7)
window = range(10, 16)
old_gaps = set(positive_gaps(prefix))
possible = [x for x in window if sidon((*prefix, x))]
assert possible == [10, 11, 14, 15]

cross_gaps = {x - a for x in possible for a in prefix}
anchor_gaps = {x - a for x in possible for a in (1, 2)}
within_gaps = set(range(1, len(window))) - old_gaps
assert (len(cross_gaps), len(anchor_gaps), len(within_gaps)) == (9, 6, 3)

cover = {9, 13}
edges = [(x - 2, x - 1) for x in possible]
assert all(cover.intersection(edge) for edge in edges)
extensions = [
    xs for size in range(len(window) + 1)
    for xs in combinations(window, size) if sidon((*prefix, *xs))
]
assert max(map(len, extensions)) == 2 and (10, 14) in extensions
print("individually admissible:", possible)
print("two-anchor edges:", edges)
print("cover:", sorted(cover))
print("complete compatible pairs:", [x for x in extensions if len(x) == 2])
print("all 64 subsets checked; maximum number of additional marks: 2")
