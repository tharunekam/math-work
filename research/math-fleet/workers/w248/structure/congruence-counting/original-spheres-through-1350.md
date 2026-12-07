# Every original signed rank through n=1350

The ten complete additional spectra from 1341 to 1350 visit 20,136,127,104 matrices in total. Every signed rank sequence is unimodal. Combined with the earlier contiguous spectrum archive through 1340, this verifies the original question at every n from 2 through 1350.

| n | Peak radius | Diameter | Penultimate sphere | Terminal sphere |
|---:|---:|---:|---:|---:|
| 1341 | 40 | 53 | 6 | 2 |
| 1342 | 40 | 51 | 158 | 12 |
| 1343 | 40 | 51 | 170 | 2 |
| 1344 | 39 | 54 | 12 | 4 |
| 1345 | 40 | 54 | 6 | 2 |
| 1346 | 40 | 51 | 174 | 10 |
| 1347 | 40 | 51 | 160 | 28 |
| 1348 | 40 | 52 | 16 | 4 |
| 1349 | 40 | 53 | 6 | 2 |
| 1350 | 39 | 52 | 18 | 4 |

All 70 terminal matrices also admit a primitive homogeneous congruence cover. At n=1347 the lower-left entry c vanishes modulo 449. At n=1348 and 1350 all terminals have b=c modulo n. At the other seven levels all have a=d modulo n. The previously proved primitive hyperplane expansion theorem then gives the closed two-copy matching for arbitrary subsets of the full target hyperplane and its congruence lifts. The isolated complete spectra at 1511 and 1805 likewise satisfy a=d for every terminal matrix.

Run `node verify-original-spheres-through-1350.cjs` to check the complete coefficient arrays against the group orders, original unimodality inequalities, determinant-one conditions, distinct terminals and the displayed primitive congruences. Add `--replay` to regenerate the full traversals.
