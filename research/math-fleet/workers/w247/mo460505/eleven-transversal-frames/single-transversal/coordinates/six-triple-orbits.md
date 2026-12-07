# A point orbit of arc type in a singly transversal cyclic direction design

Suppose a Steiner 2-(66,6,1) design admits a permutation of order 11 with six point orbits of length 11 and exactly one orbit of blocks that are transversals of the six point orbits. Then at least one point orbit meets every block in at most two points.

Each block orbit has length eleven, because a block of size six cannot be a union of eleven-cycles. The transversal orbit can be normalized to the eleven blocks whose six coordinates agree. The matrices in the [single-transversal census](../) record the occupancies of the other twelve block orbits. Each point-orbit row has weighted within-row difference budget five; hence each cell has size at most three. Filtering the 1,673 singly transversal canonical matrices for a triple cell in every row leaves 565 cases. The first step uses the effective coordinate multipliers, translations and permitted column/order symmetries described in [the coordinate search](README.md). For every such matrix, the search considers every physical placement of its six point orbits subject to the within- and between-orbit pair equations. The six-layer count is zero in every case.

| Number of placed point orbits | Total surviving placements in the chosen order |
| ---: | ---: |
| 1 | 1,130 |
| 2 | 72,052 |
| 3 | 17,984,961 |
| 4 | 538,987 |
| 5 | 10 |
| 6 | 0 |

The complete run traversed 2,871,899,945 recursive states. [The 565 records](all-565-native.jsonl) specify each canonical index once and the individual layer counts. The [native checker](physical.cpp) also realizes the positive 33-point Bose calibration and reconstructs its physical pair incidences. [Native replay notes](native.md)

## Each five-orbit frontier fails unrestricted completion

The ten survivors on five point orbits come from seven matrix indices. Index 517 contributes four. Each other index, 56, 119, 195, 216, 230 and 381, contributes one. The [literal orbit representatives](five-frontier.jsonl) are enough to discard all symmetry requirements on the eleven missing points.

In every survivor the 143 old blocks are distinct, have sizes between two and six and contain every pair of its 55 old points once. Every old point occurs on thirteen blocks. Suppose these 143 blocks were the traces of a Steiner 2-(66,6,1). Each old block would have to lie in a different completed block, since distinct traces cannot belong to the same completed row in such an extension. The 143 blocks already exhaust the available rows. For any prospective new point, the traces of its thirteen incident blocks must be pairwise disjoint, cannot already have size six, and must cover every old point once.

For each of the ten survivors, exactly one selection of unsaturated blocks partitions the 55 points. It consists of rows 0 through 10, the eleven transversal five-point rows. There is no thirteen-block partition. Consequently none can be the full restriction of a 66-point Steiner direction design, whatever action is imposed on the eleven missing points. This conclusion is specific to these ten physical partial structures.

To replay from this directory:

```sh
node search.mjs input 0 565 > ranked.txt
c++ -O3 -std=c++20 physical.cpp -o physical
./physical < ranked.txt > all-565-replayed.jsonl
cmp all-565-native.jsonl all-565-replayed.jsonl
c++ -O3 -std=c++20 five-witness.cpp -o five-witness
awk '$1==56 || $1==119 || $1==195 || $1==216 || $1==230 || $1==381 || $1==517' ranked.txt | ./five-witness > frontier-replayed.jsonl
cmp five-frontier.jsonl frontier-replayed.jsonl
node five-frontier.mjs five-frontier.jsonl
```

The final verifier expands every base block into eleven blocks, checks all 1,485 old point pairs and all 55 replication numbers independently, and exhausts covers by branching on an uncovered point with the fewest admissible rows. Thus its rejection of arbitrary extensions does not depend on the coordinate search's sixth row solver.
