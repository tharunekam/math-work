from collections import Counter
from itertools import combinations

base = ((0, 2, 5, 9), (0, 1, 12, 18), (0, 8, 16, 24))
blocks = {tuple(sorted((x + t) % 32 for x in block))
          for block in base for t in range(32)}
degrees = Counter(x for block in blocks for x in block)
pairs = Counter(pair for block in blocks for pair in combinations(block, 2))
assert len(blocks) == 72
assert set(degrees.values()) == {9} and len(degrees) == 32
assert len(pairs) == 432 and set(pairs.values()) == {1}
print("72 blocks, 32 points of degree 9, 432 distinct pairs, weight-square sum 288")
