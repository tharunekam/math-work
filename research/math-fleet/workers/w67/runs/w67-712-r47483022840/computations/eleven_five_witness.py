from itertools import combinations
from collections import Counter

missing = (14,21,56,73,98,133,138,145,148,196,274,289,324,388,448,
           515,548,592,672,776,1027,1060,1104,1184,1288,1537,1538,1544,1792)
assert len(missing) == len(set(missing)) == 29
assert all(0 <= e < 2**11 and e.bit_count() == 3 for e in missing)
quints = [sum(1 << i for i in q) for q in combinations(range(11),5)]
histogram = Counter(sum(e & q == e for e in missing) for q in quints)
assert len(quints) == 462 and 0 not in histogram
print('coverage histogram:', sorted(histogram.items()))
print('degrees:', [sum(e >> i & 1 for e in missing) for i in range(11)])
print('present triples:', len(list(combinations(range(11),3))) - len(missing))
