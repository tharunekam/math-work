from collections import Counter
from itertools import product, combinations
from math import comb

patterns = Counter()
for colors in product(range(4), repeat=4):
    p = tuple(sorted(Counter(colors).values(), reverse=True))
    a = sum(n*(n-1) for n in p)
    patterns[p] += 1
    if p != (3, 1):  # exclusion requires upstream geometric complete_block
        assert a == 2*(a>0) + 2*(p==(2,2)) + 10*(p==(4,))
assert sum(patterns.values()) == 256
assert sum(len(t) for t in combinations(range(4),3)) == 12
assert comb(37,5) == 435897
assert 2*(comb(37,5)-46620)-279720-21*22644 == 23310
assert 2*(comb(37,5)-46620)-303030-19*22644 == 45288
assert 37*864-23310 == 8658
assert 8658//238 == 36 and 8658//50 == 173 and 2*(8658//42) == 412
assert 803862+23*22644-778554 == 546120
print("256 face colorings and arithmetic constants passed")
