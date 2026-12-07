# Independent symmetries of the two support collections

In the [five-section construction](README.md), let B be the 26 six-group supports and H be the 26 triples of the zero section. Each triple is assigned to a six-set containing it. The earlier [marked rigidity theorem](marked-rigidity.md) rules out permutations preserving B, H and that assignment. Here a common symmetry of B and H may permute the compatible assignments.

**No construction exists when B and H have a common automorphism of order thirteen**, even when the assignment and every field label are unrestricted. There are only four coarse designs to examine in the published Kaski catalogue. In cyclic coordinates the 22 orbits of triples give four Steiner triple systems. For each candidate triple system the bipartite graph joins a triple to the six-sets containing it. All perfect matchings are enumerated. The search allows an arbitrary matching between the two collections.

| Coarse group | Primary ID within its group-order file | Triple systems with a perfect matching | Perfect matchings | Full field inequalities needed | Liftings |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 13 | 1 | 2 | 2 | 0 | 0 |
| 39 | 1 | 4 | 29,293 | 3 | 0 |
| 39 | 2 | 4 | 320 | 0 | 0 |
| 156 | 1 | 4 | 4 | 4 | 0 |
| **Total** | | **14** | **29,619** | **7** | **0** |

The [full order-thirteen receipt](order13-independent.json) also gives the nullity histogram per coarse design.

## Counting the broader search

For an order-three action with one fixed ground point, directly partitioning the 78 pairs by triple orbits gives 1,944 invariant labelled Steiner triple systems. For an involution with three fixed points there are 11,520. No such triple system has an involution fixing a single point. Other cycle types are excluded by the fixed-subsystem bound or direct orbit counting. The same perfect-matching enumeration gives the following finite search space. Counts from different primes or subgroup classes may overlap.

| Prime | Coarse group orders | Total compatible matchings |
| ---: | --- | ---: |
| 2 | 2, 4, 6, 12, 156 | 4,992,668 |
| 3 | 3, 6, 12, 39, 156 | 5,298,965 |
| 13 | 13, 39, 156 | 29,619 |

The [per-record inventory](independent-inventory.json) stores matched triple-system counts and matching counts. In the order-two data only subgroup representatives with three fixed points are stored, in the order returned by the checker. The order-three list contains one record for every primary catalogue ID. This table counts combinatorial matchings; its order-two and order-three entries include candidates whose field labels are still under investigation.

For the order-three cases with coarse automorphism order 12, 39 or 156, all 78,441 matchings have already failed the field checks. This includes 60,537 assignments on the two order-39 designs, 16,532 on the ten order-12 designs and 1,372 on the order-156 design. A second unrestricted matrix elimination gives the same rank distribution as the contracted approach below for all 1,372 matchings on the last design.

## Reproducing the lifting test

The coefficient matrix before specifying H has 78 rows and 156 possible labelled incidences. Its column for a position depends only on its six-set and its group index. Choosing a heavy triple leaves exactly three columns per six-set, hence 78 active columns. Compute a basis of the 156 columns once per coarse model, express the other columns in that basis, and contract the selected basis columns. Only the rows of unused basis columns and the columns of selected nonbasis elements enter the remaining elimination. Back-substitution tests whether every selected coordinate can be nonzero. The ordinary field solver checks the complete distinctness conditions on every remaining candidate, and would explicitly develop any positive 66-point design.

Run `node assignment.mjs d1365ao39.txt 13 lift` on the [primary Kaski catalogue file](https://users.ics.aalto.fi/pkaski/misc-2des.html). Choose prime 2, 3 or 13 and mode `count` or `lift`. Optional final arguments bound the primary catalogue IDs. The [source](assignment.mjs) accepts the original GAP records or an array of compact integer block masks and permutation generators.

## Kernel-checked certificate soundness

[FiveSectionRowCertificate.lean](row-certificate/FiveSectionRowCertificate.lean) proves the algebraic implication underlying the cyclic exclusion. If a displayed coefficient array reproduces a target expression column by column as a linear combination of the homogeneous incidence equations, the target vanishes on every solution. The proof is generic over the listed arithmetic laws and does not depend on any axioms. Stock Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, accepted the exact source. The [raw compiler output](row-certificate/stock-4.33.1.log) includes a single auxiliary unused-instance warning. Source SHA-256 is `c52fb6c593ced444de3589d9f017de5c4aa6826ce71b2f8cd5feabf4ba17ca6f`, and the accepted object SHA-256 is `bc1a7ef24466849419edd88314255c40a6a04557c989e3d9c90073cbd3b3576a`.

The separate native Node checker verified every coefficient of all 32 [cyclic witness arrays](cyclic13-certificates.json). Their input SHA-256 is `c403867dbd000bcd4ca47eaeeda7a5502ea895e1aae011e442e6a15d05da8707`.
