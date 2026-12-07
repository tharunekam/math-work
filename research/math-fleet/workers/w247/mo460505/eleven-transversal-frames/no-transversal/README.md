# An order-eleven action has a point orbit that meets a block in three points

Let a group of order eleven act nontrivially on a Steiner 2-(66,6,1) design. Some eleven-point orbit of the action meets a block in three points. This imposes a condition on an action by itself, with no additional group symmetry or parallel-class hypothesis.

The action has six regular point orbits and thirteen regular block orbits. The [no-invariant-spread theorem](../single-transversal/coordinates/no-invariant-spread.md) excludes every orbit of transversal blocks. If all six point orbits were arcs, each row of the 6-by-13 occupancy matrix would have five doubles, three singles and five zeros. A column sums to six and cannot be all ones. Two distinct rows have scalar product eleven, because every difference in their relative coordinates must occur once. The [full canonical row enumerator](../single-transversal/matrices.mjs), run with `0 A`, gives 23 matrix classes: 16 with no transversal, six with one and one with three. The [independent verifier](verify-six-arcs.py) checks that the 16 supplied matrices pass the occupancy constraints and are inequivalent under row and column permutations.

The physical solver tests these 16 matrices without preassigning any transversal. In every row its five double cells have the five undirected differences in arbitrary order. Translate each base block when it first meets a placed point orbit to normalize that cell. After the first point orbit, the independent coordinate origin of each new point orbit can normalize its first cell on a previously touched block to zero. The previously untouched blocks can still be translated to make their first cell zero. Within a pair of point orbits the masks therefore have to tile all eleven residues, including zero. A nonzero common multiplier normalizes the first row's difference assignment. Each search reconstructs the full physical pair table before accepting a six-row solution.

The search examined 51,591,162 recursive states. The numbers of placements after one through six point orbits were 384, 12,672, 358,497, 2,830, 0, 0. On the positive control the same coordinate solver recovers a Steiner triple system with 33 points and 176 blocks. The 66-point run has thirteen block orbits. The positive control has sixteen three-point block orbits.

```sh
node ../single-transversal/matrices.mjs 0 A
c++ -O3 -std=c++20 physical.cpp -o physical
./physical < bose-33-input.txt > bose-replayed.json
cmp bose-33-receipt.json bose-replayed.json
python3 input.py six-arc-matrices.json | ./physical > six-replayed.jsonl
cmp six-arc-receipt.jsonl six-replayed.jsonl
python3 verify-six-arcs.py
```

[16 matrices](six-arc-matrices.json) · [Complete physical receipt](six-arc-receipt.jsonl) · [Bose positive control](bose-33-receipt.json)
