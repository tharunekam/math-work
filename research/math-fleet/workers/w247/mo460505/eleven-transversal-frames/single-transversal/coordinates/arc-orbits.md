# Two 11-point orbit arcs are necessary

A Steiner 2-(66,6,1) design with a semiregular 11-cycle action on six point orbits and exactly one orbit of transversal blocks has at least two point orbits that are arcs. Here an arc meets every block in at most two points.

The [565-matrix obstruction](six-triple-orbits.md) treats matrices in which all six point rows contain a triple. This next search covers all 399 canonical matrices with precisely one point orbit containing no triple cell. It considers every admissible difference profile for the five other point rows and every permutation of the five nonzero unoriented differences on the remaining row. With the uniquely transversal orbit normalized, the [same physical search](physical.cpp) tests the actual coordinate placements. The pair and cell difference conditions and symmetry normalizations are those of the [original solver](README.md). All 399 sixth-layer counts are zero; in fact no fifth physical row survives for the search ordering in these cases.

The 399 additional cases use 45,636 normalized two-point-orbit anchors and 2,197,453,812 recursive visits. Their layer-count vector is [0, 798, 45,636, 10,574,654, 293,474, 0, 0]. Combined with the 565 previous matrices, this excludes 964 of the 1,673 canonical matrices having a unique transversal block orbit. The remaining 709 matrices have two or more point orbits of arc type.

The mixed-occupancy input printer reports the original matrix indices in the four JSON shards. The 565-case receipt uses dense indices within its own filtered list. The two populations are disjoint by their distinct numbers of rows without a triple.

```sh
node mixed-input.mjs 1 | ./physical > one-arc-orbit-replayed.jsonl
cmp one-arc-orbit.jsonl one-arc-orbit-replayed.jsonl
```

[All 399 checked cases](one-arc-orbit.jsonl) · [Input printer](mixed-input.mjs)
