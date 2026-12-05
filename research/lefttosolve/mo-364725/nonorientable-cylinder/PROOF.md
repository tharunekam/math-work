# An integral completion of the nonorientable 6,465-vertex double mapping cylinder

The input is the order complex of the finite poset described in `../crt-mapping-cylinder/NEXT-NONORIENTABLE.md`, with central M6×RP² mapping to M2×RP² and, by projection, to M3. The mod-two and mod-three Mayer–Vietoris arguments there establish integral acyclicity. No additional lower-dimensional faces are assumed.

The physical simplicial flag counts, in dimensions zero through five, are (6,465, 176,888, 1,017,498, 2,219,754, 2,070,720, 698,040). All 2,070,720 four-dimensional faces belong to the boundary matrix of top simplices. There are 4,188,240 nonzero signed top incidences. Among the corresponding rows 17,280 have one entry, 2,006,640 have two, 29,520 have three and 17,280 have four. [Independent bounded reconstruction and checks](https://github.com/tharunekam/math-work/actions/runs/47493058672)

## Physical determinant

Fix barycentric vertex 0 according to `face-matrix.cpp`. Exactly 10,840 old five-simplices through this vertex have their own four-dimensional opposite-face rows. Project to coordinates avoiding the apex and set these unit columns and their rows aside. The remaining 687,200 old facets have 1,971,430 two-entry signed rows. In the initial sorted order, a signed spanning forest of these rows gives five graph components. After two unit sheet pivots, the remaining three coordinates support just the row classes 2e₀, 3e₀, 2e₀−e₂, 2e₀−e₄, 2e₂, 3e₂, 2e₄ up to signs. This calculation on a fixed forest does not prohibit another basis.

Each of the five components has an unbalanced signed cycle. With the reproducible seed-one shuffle in `face-matrix.cpp`, the forest again has 687,195 edges, and five further actual rows now give a unit determinant. The full selected row set consists of 698,040 distinct physical four-simplex vertex lists. It has SHA-256 `94853a6a1d73fae51ec83b0b4e49f6d39012563aa238cd960726c0f33a545965` in the recorded compact binary format. The exact selected-row file compressed with gzip is committed under `receipts/47493403411-1/selected.bin.gz` at `834cf394eee527e0953700fd03431f0aeabf3639`.

The separate `verify-physical.cpp` implementation reads the rows and reconstructs the signed boundary entries by deleting each vertex of each actual top flag. The selected square matrix has 1,395,367 nonzeros. The selected chart has 10,840 distinct unit columns, followed by 687,195 actual signed graph edges. A separate graph traversal verifies that this is a forest with five components and constructs fresh consistent orientations. In its component order the remaining five physical rows give
```text
 1   0   0   0   0
 1  -1   0   0   0
-1   0   0  -1   0
-2   0   1   0   0
 2   0   0   0  -1
```
with determinant +1. Forest signed difference rows identify a free generator for each component with no torsion. Hence the absolute determinant of the full physical matrix is one. [Exact physical verification and archived certificate](https://github.com/tharunekam/math-work/actions/runs/47493403411)

The full integral four-cycle lattice of the complete four-skeleton has a coordinate chart indexed by five-element sets omitting vertex 0: the boundary of the corresponding apex five-simplex gives a signed coordinate unit, while a cycle supported entirely on faces through vertex 0 vanishes by its coefficient at each opposite face. Therefore adding the apex five-simplex for every complementary chart row gives a basis with the old top simplices. Include the complete four-skeleton. There are 93,897,379,125,705,792 chart coordinates and 93,897,379,125,007,752 added apex simplices, represented by this deterministic rule. Vanishing of integral homology follows from complete lower skeleton and this basis of the four-cycle lattice. Each added simplex is genuinely new because each already-apical old simplex had its unit row among the selected coordinates.

The same chosen physical unit row minor yields an integral spanning four-tree of the input: use precisely the unselected four-faces, all originally present faces below dimension four, and no five-faces. The coordinate projection of the integral four-cycle group of the input onto the omitted rows is an isomorphism since its basis consists of the old five-boundaries. This gives the vanishing high homology of the resulting four-tree. Thus this actual complex is excluded as an obstruction in both formulations. The unrestricted root remains open.

From this directory the generated and committed certificates are reproducible with GNU C++20.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -Werror face-matrix.cpp -o face-matrix
g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -Werror verify-physical.cpp -o verify-physical
./face-matrix 0 1 selected.bin
./verify-physical selected.bin
sha256sum selected.bin
```
