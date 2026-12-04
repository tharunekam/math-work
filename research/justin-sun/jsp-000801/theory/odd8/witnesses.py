"""Check both exact lower bounds by counting subset sums with ordinary integers."""
from itertools import combinations
import json


def subset_count(values):
    sums = {0}
    for x in values:
        sums |= {y+x for y in sums}
    return len(sums)


for values in [list(range(1,14,2)), list(range(1,11)) + [12,13,15]]:
    basis = next(list(s) for s in combinations(values,4) if subset_count(s) == 16)
    counts = [subset_count(s) for s in combinations(values,5)]
    assert max(counts) < 32
    print(json.dumps(dict(values=values, dissociated_four=basis, five_sets=len(counts),
                          maximum_five_subset_sums=max(counts), dimension=4)))
