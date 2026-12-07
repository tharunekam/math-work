from itertools import combinations_with_replacement
from collections import defaultdict
import json

row = [0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722]
fibres = defaultdict(list)
for sites in combinations_with_replacement(row, 4):
    fibres[sum(sites)].append((sum(x*x for x in sites), sites))

differences = {}
for total, fibre in fibres.items():
    for p, hi in fibre:
        for q, lo in fibre:
            if p > q:
                differences.setdefault(p-q, (total, hi, lo))

chain = []
for value in sorted(differences):
    if not chain or value > 4*chain[-1]:
        chain.append(value)

assert sum(map(len, fibres.values())) == 8855
assert len(fibres) == 7723 and len(differences) == 1191
assert chain == [438,3918,18598,74638,298872,1198998,4797806,19405498]
assert len({sum(e for i,e in enumerate(chain) if mask&(1<<i)) for mask in range(1<<len(chain))}) == 256
print(json.dumps(dict(quadruples=8855, physical_sums=len(fibres), positive_defects=len(differences), factor_four_chain=chain, distinct_subset_sums=256)))
