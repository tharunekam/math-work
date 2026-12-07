"""Validate the 30-point positive support extremizer without finite-field software."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json

path = Path(__file__).with_name("packing-support-30-witness.json")
obj = json.loads(path.read_text())
blocks = list(map(tuple, obj["blocks"]))
assert len(set(blocks)) == len(blocks) == 109
assert all(len(set(line)) == len(line) == 4 for line in blocks)
degrees = Counter(x for line in blocks for x in line)
assert set(degrees) == set(range(112))
assert Counter(degrees.values()) == Counter({1:82,10:12,13:18})
pairs = [pair for line in blocks for pair in combinations(sorted(line),2)]
assert len(set(pairs)) == len(pairs) == 654
weights = [(degrees[x]-1)//3 for x in range(112)]
assert sum(weights)==108 and sum(w>0 for w in weights)==30
assert len({v for v in degrees.values() if (v-1)%3})==0
print(json.dumps({"vertices":112,"blocks":109,"distinct_pairs":654,"weights":{"0":82,"3":12,"4":18},
                  "positive_support":30,"weight_sum":108,"square_weight":sum(w*w for w in weights)},indent=2))
