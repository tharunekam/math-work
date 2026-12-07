# The four-layer frontier has no unrestricted 22-point completion

Take the 565 canonical single-transversal matrices whose six point layers all contain a triple cell. For the layer order fixed separately by the coordinate search, all 538,987 partial placements on four layers fail a necessary condition for completion to a Steiner 2-(66,6,1) design. The 22 points still to be added may be placed without any cyclic symmetry requirement.

Each partial placement retains the 143 indexed block traces on 44 old points. The pair constraints already placed imply that any two old points lie together on a unique indexed trace, and every old point is in thirteen traces. A completion respecting the placement must extend these 143 rows. At a new point its thirteen incident rows partition the old points by their nonempty traces. Saturated six-point traces are unavailable. The remaining incident rows, if any, must be empty old traces.

Fix a nonempty unsaturated trace of size s. Its completed row must contain 6−s new points, each requiring such a partition through this trace. If there are no empty traces, the resulting partitions must all be distinct: otherwise two of the new points share two or more completed blocks. When empty traces are present the checker uses only the weaker requirement that at least one partition exists. It tests one trace per translation orbit, which suffices for a necessary condition even when the future extension has no automorphisms. A minimum-options exact-cover search exhausts the partitions on the 44 old points, stopping as soon as the required number is reached.

The native run regenerated exactly the four-layer count in [every original matrix record](../all-565-native.jsonl). Its survivor file is empty. This strengthens the [older five-layer noncompletion](../six-triple-orbits.md) on the specified four-layer frontier. The result concerns extensions of these indexed block traces; it allows every possible filling of the missing incidences.

The independent positive control removes 22 points from each of the two actual W247 66-point designs for each of three fixed random seeds. It first checks all 946 old pairs, all 44 old degrees and all 143 block lengths before applying the same pencil test. All six known-completable samples pass.

```sh
c++ -O3 -std=c++20 four-physical.cpp -o four-physical
node ../search.mjs input 0 565 | ./four-physical > survivors-replayed.jsonl 2> per-matrix-replayed.txt
cmp survivors.jsonl survivors-replayed.jsonl
cmp per-matrix.txt per-matrix-replayed.txt
c++ -O3 -std=c++20 calibrate.cpp -o calibrate
python3 replay.py ./calibrate
```
