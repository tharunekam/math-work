# An order-eleven automorphism fixes no parallel class in a Steiner 2-(66,6,1) design

Every parallel class of a Steiner 2-(66,6,1) moves in an orbit of length eleven under any order-eleven automorphism. In particular its number of parallel classes is divisible by eleven. An order-eleven automorphism cannot stabilize a resolution into thirteen parallel classes.

The [semiregularity argument](../../../eleven-subgroup-normalizer/README.md) gives six eleven-point orbits. A six-block cannot itself be fixed. An invariant parallel class must therefore consist of the eleven translates of one block. Its eleven translates are disjoint exactly when the block meets each of the six point orbits once. The [earlier multiple-transversal calculation](../../AT-MOST-ONE-SPREAD.md) excludes two or more such orbits. It remains to consider exactly one.

Normalize the first transversal to contain six zero coordinates, one per point orbit. The multiplicities on the twelve other block orbits constitute one of the 1,673 [canonical matrices](../README.md). The two possible point-row types are determined by the five nonzero unoriented differences modulo eleven. A triple-bearing row has one triple and two doubles. An arc row has five doubles. Each [physical search](physical.cpp) considers the shapes of every occupied cell and the compatible relative translations across earlier point rows. First occurrences of a new block orbit allow an independent choice of its origin. Common nonzero coordinate multipliers normalize the first point row. The positive 33-point Bose replay checks the coordinate solver against a known design.

| Arc point orbits | Canonical matrices | Normalized two-row placements | Four-row placements | Five-row placements | Six-row completions | Recursive visits |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 565 | 72,052 | 538,987 | 10 | 0 | 2,871,899,945 |
| 1 | 399 | 45,636 | 293,474 | 0 | 0 | 2,197,453,812 |
| 2 | 342 | 47,068 | 185,570 | 0 | 0 | 2,012,925,293 |
| 3 | 230 | 40,356 | 89,189 | 0 | 0 | 1,584,469,919 |
| 4 | 110 | 25,120 | 39,519 | 0 | 0 | 736,416,975 |
| 5 | 21 | 11,268 | 4,130 | 0 | 0 | 86,002,583 |
| 6 | 6 | 4,752 | 1,460 | 0 | 0 | 13,909,452 |
| **Total** | **1,673** | **246,252** | **1,152,329** | **10** | **0** | **9,503,077,979** |

The five new per-matrix files below use the canonical matrix's position in the original four shards. The zero-arc receipt uses the dense index among the 565 matrices in that population. The verifier checks the complete identifier set of each population independently, and then recomputes every total. The ten five-row survivors also have an independent [55-point noncompletion certificate](six-triple-orbits.md).

[Zero](all-565-native.jsonl) · [One](one-arc-orbit.jsonl) · [Two](two-arc-orbits.jsonl) · [Three](three-arc-orbits.jsonl) · [Four](four-arc-orbits.jsonl) · [Five](five-arc-orbits.jsonl) · [Six](six-arc-orbits.jsonl) · [Audit program](verify-all-spreads.py)

Run the following commands in this directory. The mixed input printer can generate each group from one through six separately.

```sh
python3 verify-all-spreads.py
c++ -O3 -std=c++20 physical.cpp -o physical
node mixed-input.mjs 3 | ./physical > three-replayed.jsonl
cmp three-arc-orbits.jsonl three-replayed.jsonl
```

For a hypothetical 133-point Steiner geometry with an order-eleven automorphism fixing a point, this proves that none of the thirteen orbits of planes through that point partitions its other 132 points. Order-eleven direction designs with zero invariant parallel classes are still possible on the evidence here.
