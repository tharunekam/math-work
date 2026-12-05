# A 24-vertex acyclic example of witness-local stellar failure

The cofactor failure in `PHYSICAL-LOCAL-DEFECT.md` also occurs with only 153 tetrahedra. The compact case has 24 vertices, 168 edges, 298 triangles and 153 tetrahedra, including a triangular cap outside the tetrahedral facets. Its augmented integral boundary matrices have ranks 1, 23, 145 and 153. All nonzero Smith invariant factors are one. Every reduced integral homology group vanishes.

The fiber starts with a 9-gon whose oriented boundary wraps three times around the three-edge base circuit. Partition its boundary edges into consecutive sectors of lengths 2,2,1,2,2 and put one interior vertex in each. Cone every boundary edge to its sector vertex, bridge successive sectors with a triangle, and fill the resulting inner pentagon by a fan from its reflection-fixed vertex. Within each sector the adjacent boundary labels are distinct, so the identification produces an actual abstract simplicial complex with eight vertices, 24 edges and 17 triangles. Its sole reduced integral homology is H₁=ℤ/3. Reflection reverses the base circuit and fixes the center of the one-edge sector.

Take three interval slabs around a circle. Each triangular prism has the three usual staircase tetrahedra determined by the ordering of its three source vertices. Apply the simplicial reflection at the last join. Each slab uses its own pair of vertex layers, making the gluing an abstract simplicial complex. Cap the triangle (5,13,21) along the fixed-vertex section. The rank and integral homology computation checks the complete construction independently of the mapping-torus interpretation.

At the old tetrahedron (1,3,17,18), the selected 154 physical coarse rows have cofactor magnitudes 0,2,3,4 occurring 127,15,11,1 times, respectively. Thus no 153-row subset has determinant of magnitude one. Signed contributions in vertex-deletion order are (3,−2,−4,3). The first two triangles form a split whose sum is one. In the literal subdivided incidence matrix the 155 selected ordinary rows form a signed spanning tree on 156 columns, and the remaining row contracts to −1. There is also a coarse unit using one outside triangle, (8,9,17).

```sh
python compact153.py > compact153-tetrahedra.json
python compact_homology.py
python physical_descent.py compact153-tetrahedra.json compact153-witness.json --replay
```

The top-simplex stream has SHA-256 `ecd652ef5db5ba80fa0900f7e233c0c2b8097cff27253fd97874f5f9cac959b5`. The optional residual Smith-normal-form fallback in `compact_homology.py` uses SymPy; direct checks of the simplicial determinants use Python integer operations. This example retains the original distinction between failure on the chosen old rows and the global existence of a physical unit.
