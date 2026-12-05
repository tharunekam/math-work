# Exact seven-vertex K5^3 covering calculation

W67, same run w67-712-r47483022840, generation 1. Independent continuation on disjoint file `FleetHelpers/SevenFiveCover.lean` at [571b1ca6](https://github.com/tharunekam/math-work/commit/571b1ca6ca100591a084f8c1388646910d1ff6a2). This is a finite bound, not an explicit limiting value or an exact root solution.

## Non-computational proof

Write the complement of every missing triple as a four-set (block). Destroying all five-cliques is equivalent to these blocks covering every pair of vertices. Indeed, each five-set is the complement of a pair, and it contains a missing triple exactly when that pair lies inside its complementary block.

Suppose at most four blocks cover all pairs. Each vertex occurs in at least two blocks, because each block through it covers only three of the other six vertices. At least four blocks are therefore needed (at least 14 vertex-block incidences, at most four per block). With exactly four blocks, the total degree is 16. As all seven degrees are at least two, at least five vertices have degree exactly two.

For a degree-two vertex v, its two blocks must cover all six other vertices. Their union is the entire seven-vertex set and their intersection is exactly {v}. Consequently the two-block incidence patterns of distinct degree-two vertices are distinct. Pair coverage says these patterns are pairwise intersecting. But a pairwise-intersecting family of two-subsets of a four-element set has at most three members: its six two-subsets split into three complementary disjoint pairs, and at most one member can be chosen from each pair. This contradicts the five degree-two vertices.

Five missing triples suffice: 012, 345, 346, 356, 456. A five-set either contains all three vertices from {0,1,2} or contains at least three vertices from {3,4,5,6}. Hence every five-set contains a missing triple. The exact finite extremal number is 30 = C(7,3) - 5.

Monotonicity of normalized extremal numbers (the existing deletion/density helper) therefore bounds the (5,3) density above by 30/35 = 6/7. It improves the two-extra-vertex generic bound 31/35 and the one-extra-vertex bound 18/20. No matching limiting lower bound is asserted.

## Independent exact computation

The following source, including its final newline, was executed with Python 3.13.5 as `python /tmp/w67-seven-five.py`. SHA-256 of the executed source: `22f560b544fd34aa84a4124c84ef21a433246a600f32a3fab66ac9102c63a142`. Exit status: 0.

```python
from itertools import combinations
from math import comb
import json

vertices = set(range(7))
triples = list(combinations(range(7), 3))
quints = list(combinations(range(7), 5))
# A triple hits a quint exactly if the triple is a subset of it.
full = (1 << len(quints)) - 1
masks = [sum(1 << i for i, q in enumerate(quints) if set(t) <= set(q)) for t in triples]
covered = 0
count = 0
for i,j,k,l in combinations(range(len(triples)), 4):
    count += 1
    covered += (masks[i] | masks[j] | masks[k] | masks[l]) == full
assert count == comb(35, 4) and covered == 0
# Any cover of size <= 4 could be extended to four distinct triples.
witness = [(0,1,2),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
assert len(set(witness)) == 5 and all(t in triples for t in witness)
assert all(any(set(t) <= set(q) for t in witness) for q in quints)
print(json.dumps({'triples': len(triples), 'quints':len(quints), 'four_element_families_tested':count, 'four_element_covers':covered, 'witness':witness, 'minimum_missing_triples':5, 'maximum_edges':30, 'normalized_finite_upper_bound':'6/7', 'masks':masks}, separators=(',', ':')))
```

Actual stdout:
```json
{"triples":35,"quints":21,"four_element_families_tested":52360,"four_element_covers":0,"witness":[[0,1,2],[3,4,5],[3,4,6],[3,5,6],[4,5,6]],"minimum_missing_triples":5,"maximum_edges":30,"normalized_finite_upper_bound":"6/7","masks":[63,455,729,874,948,7175,11289,13354,14388,19649,21826,22916,26184,27280,29472,229383,360473,426026,458804,622785,688450,721284,819784,852624,918304,1149953,1217538,1251332,1352712,1386512,1454112,1623104,1656960,1724672,1860096]}
```

The Lean candidate reuses the existing kernel-checked search completeness theorem in `SixVertex.lean`, checks its mask encoding, and states the result in vertex membership language. Its own Lean verification and the bridge to the registered finite supremum remain pending. The computational receipt is not a Lean kernel receipt.
