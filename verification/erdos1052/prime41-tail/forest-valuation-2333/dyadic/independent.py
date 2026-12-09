"""Reproduce the dyadic cutoff with exact integers and independent exponent selection."""
from itertools import product
from math import prod
import json

components = [(7, 13, 127, 3301), (163, 1303), (3361,), (8191,)]

def valuation_two(x):
    return (x & -x).bit_length() - 1

allocations = []
for flags in product((False, True), repeat=4):
    left = [p for flag, group in zip(flags, components) if flag for p in group]
    right = [3, 5] + [p for flag, group in zip(flags, components) if not flag for p in group]
    allocations.append((left, prod(p+1 for p in left), prod(left),
                        prod(p+1 for p in right), prod(right),
                        sum(valuation_two(p+1) for p in right)))
hits = []
for d in range(679):
    n = 41**d
    b = n.bit_length()
    for left, ln, ld, rn, rd, charge in allocations:
        if n*ln < (1 << b)*ld and (1 << b)*rn < 2*n*rd:
            a0 = b-1+charge
            a = a0 + (2-a0) % 4
            hits.append({"D":d,"b":b,"a":a,"charge":charge,"left":left})
witness = {"D":674,"b":3611,"a":3642,"charge":29,"left":[163,1303]}
assert min(hit["D"] for hit in hits) == 674
assert min(hit["a"] for hit in hits) == 3642
assert witness in hits
assert 41**679 >= 2**3637 and min(row[-1] for row in allocations) == 3
print(json.dumps({"allocations":len(allocations),"D_checked":[0,678],
                  "pairs_checked": 679*len(allocations),"survivors":hits,
                  "large_D":{"D_lower":679,"b_lower":3638,"min_charge":3,"a_lower_residue_2":3642}},
                 indent=2))
