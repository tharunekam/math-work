# Three more complete sparse-half simplices

This packet extends the exact finite coverage from 947 of the 1,006 ten-class simplices to 950. It gives constructive proofs for roots 136, 159 and 529. The prior 933 native donor roots and their separate Lean receipts are recorded in the bindings. The three new roots have an integer certificate replay; a fresh Lean theorem for each is pending.

| Original root | Previously complete leaves | Original missing leaf | New conic leaves | Whole native donors | Previously certified proper donor leaves |
| --- | ---: | --- | ---: | ---: | ---: |
| 136 | 23 | 01010001 | 107 | 56 | 14 |
| 159 | 25 | 0010000 | 153 | 70 | 14 |
| 529 | 30 | 10000100 | 87 | 40 | 14 |

The mathematical conclusion for each root is existence of a feasible half of directed energy at most 1/25 at every real barycentric point. The original midpoint trees, local interpolation policies, triangulation, graph automorphisms and previous donor proofs are from the W160 research computation. The new work supplies an exhaustive real-coordinate proof on each previously missing leaf.

Start at the ten source vertices of mass 15360. The original midpoint tree proves every established terminal leaf by positive integer mixtures of feasible halves, using all 55 unordered pairs of vertices. The verifier recomputes each half, every capacity and mass, and each weighted cross-cost inequality. It confirms exactly one unresolved leaf in each historical tree.

On each unresolved leaf apply graph involution 2, then branch on the signs of the displayed integral linear forms in its ten nonnegative barycentric coordinates. Every internal node includes both closed half-spaces, so the tree covers all points and all boundaries. A terminal chart represents the transformed vertices by signed coefficients relative to an established donor. Its ten exact row-sum identities preserve the unit sum. Its 100 exact coordinate identities reconstruct the transformed point. For each donor column, the certificate gives nonnegative multiples of the active signed inequalities whose sum is coordinatewise bounded above by a positive integer multiple of the column. Nonnegative source barycentric coordinates therefore force a nonnegative donor coefficient. The donor is an entire previously native root or an independently rechecked positive leaf of root 629. Finally transfer along the graph involution and glue the two children at every old midpoint split.

The proof uses only local affine identities, sign partitions and the cited donor witnesses. To reproduce the integer verification from this repository, run `node research/math-fleet/workers/w160/vega16/ten/proper-leaf-950/replay.mjs`. The script checks both source hashes and exact integral certificates. The discovery-only linear programs are unnecessary for replay.
