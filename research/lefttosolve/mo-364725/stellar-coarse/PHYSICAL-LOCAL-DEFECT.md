# A physical stellar unit that requires an outside old ridge

There is a finite integrally acyclic three-dimensional simplicial complex K, a tetrahedron σ of K, and a unit maximal minor after stellarly subdividing σ for which every maximal coarse minor on the selected old triangle set has determinant zero or magnitude at least two. The least number of additional old triangles needed to recover a coarse unit in this example is exactly one.

Take the degree-three member of the capped reflection mapping-torus family in the adjacent `capped-reflection-torus` directory. Its fiber has reduced homology ℤ/3 in degree one. Reflection acts by −1, and 1−(−1) is invertible over ℤ/3. The mapping torus has the integral homology of a circle, represented by its tip section. Capping that section by a disk gives integral acyclicity. The physical model has 4,860 tetrahedra; its last vertex, the disk barycenter 798, lies outside all tetrahedra. The newly introduced stellar vertex is 799.

The certificate specifies 4,861 old physical triangle rows R in the original boundary. The first 4,860 encode a connected, unicyclic signed graph on the top simplices, each edge coming from a literal triangle with exactly two incident tetrahedra. The final row e = (268,667,698) has exactly three marks. Peeling graph leaves followed by the signed-cycle determinant gives determinant of magnitude two for R without e; the unique cycle has length 19 and negative sign. In particular the 4,861-by-4,860 restricted coarse matrix has full column rank and a one-dimensional rational left kernel.

Set the coefficient of e equal to two and solve the full left null equation in signed physical coordinates. The normalized vector is the vector of maximal cofactors up to common sign: both are in the one-dimensional kernel and have e-coordinate of magnitude two. Direct multiplication gives zero in every column. Its absolute coefficient histogram is as follows.

| Absolute cofactor | Number of old triangle rows |
| --- | ---: |
| 0 | 4,780 |
| 2 | 59 |
| 3 | 19 |
| 4 | 3 |

Consequently every choice of 4,860 rows from R has a nonunit determinant. At σ = (268,667,698,766) all four boundary triangles are in R; their cofactor terms, including each triangle's incidence orientation at σ, are (3,3,−4,−2) in vertex-deletion order. Split indices {0,2} from {1,3}. The sum on the first part is −1. An independent direct check replaces σ with the four actual tetrahedra using 799, recomputes the physical boundary, and adds the internal triangles (268,698,799) and (667,766,799) to R. The 4,862 selected ordinary triangles form a spanning tree on the 4,863 refined columns; e evaluates to −1 after signed tree contraction.

The four crossing edges each have an unselected occupied triangle. Examples in the same order are (268,667) ⊂ (268,667,688), (268,766) ⊂ (268,314,766), (667,698) ⊂ (1,667,698), and (698,766) ⊂ (666,698,766). There is nevertheless an original unit: discard (667,698,766) and e from R and insert (0,23,422). A second spanning-tree and physical-branch calculation certifies it.

## Replay

```sh
node emit_degree3_tetrahedra.js > tetrahedra.json
python physical_descent.py tetrahedra.json degree3_local_defect.json --replay
```

The SHA-256 of the ordered tetrahedra array is `496ae0eb6a0f945967edc6920ccf93c504c2c952055cf7854c4b0cf6fb4b4ddc`. The certificate's bit at position i, read least-significant-bit first within each byte, selects the i-th triangle in the lexicographically sorted list of all triangles occurring in tetrahedra. The exceptional row is stored separately. The Python program unpacks the physical rows, verifies every graph sign and kernel equation, reconstructs the stellar tetrahedra, and compares its new result with the archived certificate.

This example excludes a universal descent argument that only deletes rows of one refined stellar witness. The full original existence question remains open. Wedging q disjoint copies at a single vertex and performing the q displayed subdivisions also gives examples requiring exactly q outside old rows: each top boundary block has rank 4,860, and any physical maximal unit must select such a unit in every block.
