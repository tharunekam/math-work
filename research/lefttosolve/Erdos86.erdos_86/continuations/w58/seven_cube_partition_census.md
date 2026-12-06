# The seven-cube partition census and the exact eight-cube maximum

In a square-free cube graph assume every square is empty, has two opposite edges, or has three edges. Equivalently the missing-edge components are coordinate subcubes, and distinct components never fix exactly two common coordinates to opposite bits. The equivalence is proved in missing_edge_subcube_partitions.md. A vertex's ordinary retained degree is the codimension of its component.

There are exactly **638,971,462** such labelled graphs on the seven-cube. They have **461** distinct vertex-degree histograms. The largest two edge counts are **280** and **250**. The 1,920 maximizing graphs form a single isometry orbit. In dimension eight the exact maximum is **576 edges**, attained by **337,920** labelled graphs. Every graph with at least 572 edges has exactly two maximizing seven-dimensional facets, and these facets are parallel. All statements refer to this restricted square-pattern class.

| Eight-cube edge count | Labelled graphs |
| ---: | ---: |
| 572 | 43,008,000 |
| 573 | 20,643,840 |
| 574 | 7,864,320 |
| 575 | 1,966,080 |
| 576 | 337,920 |

## Counting with one prescribed facet

Encode each tile by its fixed-coordinate mask and the bits set on that mask. Two tiles within the same facet are incompatible if they overlap or have separation two. Start with all admissible five-dimensional partitions. The 36,066 labelled partitions have 51 isometry orbits. Glue pairs of these facets as in the earlier six-cube census. To identify six-dimensional orbits, present a candidate above each of its twelve signed facets. Enumerate every isometry of that facet taking its partition to the corresponding five-dimensional representative. Two candidates lie in the same six-dimensional orbit exactly when their normalized descriptions overlap. Counting transformations that recover a fixed description gives its stabilizer in the group of size 46,080. This yields 278 orbits, 43,882 distinct normalized descriptions and 2,654,947 labelled six-dimensional partitions. Exactly one orbit, of size 1,920, maximizes the six-dimensional edge count.

Prescribe a lower six-dimensional partition and fill the opposite facet recursively. The first uncovered upper vertex must belong to some candidate tile \(T\). It can span precisely when it is also a lower tile. When it stays in the upper layer, every lower tile at old separation one from \(T\) must span to avoid a second opposing literal on the added axis. Insert those forced upper tiles immediately and reject any conflict with the current partial upper partition. Since each forced tile is already a lower component, two such forced tiles are mutually compatible. All other constraints follow from layer admissibility. A completed partition determines exactly one recursive path by its tile at the first uncovered vertex. For the one-cell lower facet there is the whole cube, or an unglued lower layer with arbitrary upper partition. Weight every other extension by its lower facet's orbit size. The search after that exception visits 1,136,584 nodes. The receipt contains the full 461 integer histograms.

The maximizing seven-cube histogram has 112 degree-four and 16 degree-seven vertices. Since every seven-cube edge lies in six of the fourteen facets, all facets of a 280-edge graph must attain the six-cube upper bound 120. The unique normalized six-cube maximum has just one extension to 280 edges. The seven-dimensional maximum therefore has a single orbit and its labelled count is 1,920.

## Eight-dimensional maximum and physical witness

If an eight-cube graph has at least 572 edges, its sixteen facets have average edge count at least \(7\cdot572/16>250\). Some facet has 280 edges. Fix the normalized maximizing seven-cube below and repeat the upper-layer completion. A selected upper tile of old codimension \(d\) and volume \(w\) contributes \(dw/2\) horizontal edges. If it stays in its layer, it also contributes \(w\) vertical edges. The unassigned upper vertices each contribute at most \(7/2+1\), allowing exact pruning below 572. The search finds 4,806 extensions reaching this threshold. For every one it recomputes each signed facet's horizontal edge count from the tile projection. Each has precisely two parallel maximizing facets, so a fixed-base tally contributes \(16\cdot1920/2\) times its value to the labelled count above. Independently constructing all 1,024 edges and 1,792 squares from the supplied 576-edge witness gives 312 empty faces, 408 opposite-two faces and 1,072 three-edge faces.

## Finite-dimensional density bound with exceptional squares

For \(j=0,\ldots,7\) use weights
\[
 10^4 w_j=(0,2973,5269,5668,6392,3702,5131,5261)_j.
\]
Every recorded degree histogram \(N_j\) satisfies \(\sum_j N_j(7\cdot10^4 w_j-10^4j)\ge0\). Thus a uniform seven-face of an admissible graph has expected density at most the expected weight of one of its random roots' degrees. In dimension \(M=4096\), given ambient degree \(d\), the number of marked incident edges has the hypergeometric law with sample size seven and \(d\) successes. Exhausting all \(4097\) possible \(d\) gives its largest expected weight, attained at \(d=2140\). Averaging over \(4096\)-faces transfers the conclusion to every \(n\ge4096\).

For an arbitrary square-free graph let \(\delta\) count squares with one edge or with two adjacent edges, as a fraction of all squares. The probability of an exceptional seven-face is at most \(\min(1,672\delta)\). Its density can exceed the expected degree price by at most \(\max_j(j/7-w_j)=33173/70000\). Consequently
\[
 p \le \frac{20088646861091426481260520}{38182232087667804364800000}
     +\frac{33173}{70000}\min(1,672\delta).
\]
The first term is \(0.5261255239\ldots\). The asymptotic zero-density conclusion at \(\delta=0\) in far_corner_bicliques.md remains stronger at large dimensions. This estimate comes from a finite seven-dimensional certificate and is valid at the stated finite threshold.
