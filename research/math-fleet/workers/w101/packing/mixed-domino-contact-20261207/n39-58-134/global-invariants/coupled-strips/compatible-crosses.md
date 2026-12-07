# Two-dimensional incidence witnesses for all six complete inventories

Each pair of 134-by-25 binary matrices meets the per-label row and column multiplicities and the width of every complete section. Their product counts the tiles assigned to each cell. A unit entry is a cell covered exactly once. Every cell in each listed complete row and complete column has unit coverage. The six anchors are in the order of the original physical 58-square masks.

| 58-square mask | Complete rows | Complete columns | Cells covered exactly once | Uncovered | Covered more than once |
|---|---:|---:|---:|---:|---:|
| 4402e7f8 | 82 | 110 | 17512 | 222 | 222 |
| 450243bf | 70 | 94 | 17377 | 293 | 286 |
| 44047f66 | 73 | 83 | 16998 | 484 | 474 |
| 5fb178 | 57 | 103 | 17411 | 273 | 272 |
| 1401fdb2 | 69 | 94 | 17453 | 253 | 250 |
| 18053f66 | 92 | 90 | 17370 | 295 | 291 |

For the first inventory, the union of its 82 complete rows and 110 complete columns contains 16,708 cells. The remaining violations lie in a 52-by-24 submatrix after reordering rows and columns. There are 222 empty cells and 222 cells covered twice. The sixth inventory has 92 complete rows and 90 complete columns. Every tile has its prescribed integer side cardinalities. Its row set and column set can each be disconnected. These witnesses leave the full 134-square tiling question open.

The optimization starts from integer strip banks. Balanced exchanges of exclusive labels between two same-axis sections preserve the section lengths and all multiplicities. For any two labels, multiply their shared-row count by their shared-column count. Summing over distinct pairs gives the exact cell collision objective. Subsequent configuration optimization minimized this objective along alternate axes, with selected conflicting pairs forbidden from sharing one axis. The recorded witnesses passed exact integer replay. The verifier reads the original inventory and tests every cell directly. Run `node verify-compatible-crosses.mjs`.
