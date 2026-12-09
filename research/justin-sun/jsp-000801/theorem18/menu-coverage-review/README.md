# Independent coverage of the rank-one and rank-two eighteen-point menus

Starting from the 140 and 3,821 independently enumerated rational equation spaces, this check regenerates every admissible set of thirteen exterior forms. It compares the complete list of the actual selected forms and associated equation spaces with the list used by the fixed-menu certificate producer.

| Rank | Input flats | Arrangements requiring a search | Flats with a qualifying selection | Thirteen-form selections | Missing | Extra |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 140 | 137 | 18 | 185 | 0 | 0 |
| 2 | 3,821 | 3,063 | 38 | 121 | 0 | 0 |

The independent flat checker provides `rank1_rows.tsv` and `rank2_rows.tsv` in primitive reduced row form. Their hashes are included. This code imports only the standard-library routines `kernel`, `rowspace`, `image`, `prim`, `add`, `U` and `menu` from the companion `fixed-menu-review/check.py`. The exporter is optional and is the only step that imports the producer or NumPy.

## Geometry of strict feasibility

Write b=Kx, where K is an exact integral basis for the rational kernel of W. Each candidate label v has at most two strict inequalities expressing |v·b|<bᵢ at its smallest possible exchanged basis index i. The order constraints are also strict homogeneous linear inequalities. If a selection is feasible, all its inequalities remain true on an open subset of the parameter space after normalizing b₅=1. A generic point of that set lies on none of the restriction hyperplanes which are proper in the parameter space. Thus a selection is feasible exactly when its inequalities are all positive in some open chamber of the arrangement. An identically zero restriction is handled directly. An absent inequality is always satisfied.

For proof of chamber coverage, fix a qualifying chamber C. Its closure on b₅=1 is a bounded full-dimensional polytope in the section, since the ordered coordinates satisfy 0≤b₁≤⋯≤b₅=1. Its dimension is d−1 with d=5−rank(W). Choose a flag of faces of that polytope from a vertex through faces of every dimension up to C. Choose a sequence of supporting arrangement walls so that the successive affine spans in the flag are intersections of successively fewer chosen walls. This is possible by choosing a wall containing each face but not containing the next larger one. The resulting d−1 independent affine walls meet at the vertex.

Their restrictions along with b₅ give an invertible d-by-d matrix. In its dual coordinates, the vertex has section coordinate one and all d−1 wall coordinates zero. Starting with the one-dimensional face, open one wall coordinate at a time in the order prescribed by the flag, using successive powers of a positive infinitesimal. At each step, the signs of walls which vanish on the preceding face but not on the enlarged face are determined by one common transverse direction; orient it toward that larger face. Contributions parallel to the preceding face vanish on exactly these walls. After all steps the infinitesimally perturbed point lies in C. Equivalently, use a sufficiently small positive real in place of the infinitesimal, since there are only finitely many walls.

The C++ checker enumerates every set of d−1 chosen walls, both orientations of every transverse coordinate, and every order. It obtains each wall sign from the first nonzero exact cofactor dot product in that hierarchy. A vertex at which fewer than thirteen labels meet even the weak inequalities can be discarded, as can a vertex violating a weak order inequality. These tests hold throughout the closures of all qualifying chambers. The checker bounds the absolute input matrix entries by 1,000, making all determinants and signed scalar products smaller than 24×1,000⁴ and within signed 64-bit arithmetic. All input transformations, class formation and rank calculations use arbitrary-precision Python integers.

From each open chamber, form every thirteen-subset of active labels. Keep exactly those whose repeated-triple differences generate the entire prescribed W. Computing the oriented differences relative to one representative per class suffices, since differences between two other representatives are obtained by subtraction. Flats with too few labels or insufficient total generator rank are skipped. The producer used a different strict-feasibility algorithm, testing subsets of precomputed weak extreme rays through bitset intersections. The exported reference keys consist of the canonical row space and thirteen sorted vectors, each normalized only by its overall sign.

## Reproduction

With `fixed-menu-review` next to this directory, run the following from here. The flat files appearing in these commands are frozen copies.

```sh
c++ -std=c++20 -O2 -Wall chambers.cpp -o /tmp/jsp801_chambers
python3 -B enumerate.py 1 rank1_rows.tsv /tmp/jsp801_chambers rank1.replayed.json --expected expected1.json
python3 -B enumerate.py 2 rank2_rows.tsv /tmp/jsp801_chambers rank2.replayed.json --expected expected2.json
cmp rank1.replayed.json actual1.json
cmp rank2.replayed.json actual2.json
```

To reproduce the producer's two reference files, pass its theory root, the desired rank, and the new output path to `export_reference.py`. Its required input files are the corresponding cells, rank-two flat list and label-generation scripts in the original theory directory. The main verification needs only the frozen reference keys, two independently generated inventories and standard Python/C++.
