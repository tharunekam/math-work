# Unrestricted supports of the sixteen maximal Grötzsch signatures

Let H be the disjointness graph on the sixteen maximal independent sets of the eleven-site Grötzsch graph, in the order used in Maximal-mark-signatures.md. The original rows of that graph, in bit numbering from zero, are 594, 165, 330, 660, 297, 1042, 1029, 1034, 1044, 1033 and 992. These rows are themselves eleven maximal independent sets. Appending 417, 834, 676, 360 and 720 gives the full sixteen signatures in physical order. The checker verifies maximality directly against all 2,048 masks before reconstructing H.

Of the 65,536 labeled supports of H, **65,269** map to Vega13 or an Andrásfai graph. The remaining 267 make up 37 graph isomorphism types. Here and below the empty support is included in the census; every normalized capacity vector has nonempty support.

| Occupied sites | Map to Vega13 | Additional maps to Γ4 | Neither family | Isomorphism types in final column |
|---:|---:|---:|---:|---:|
| 0–10 | 58,651 | 0 | 0 | 0 |
| 11 | 4,318 | 50 | 0 | 0 |
| 12 | 1,675 | 80 | 65 | 8 |
| 13 | 410 | 35 | 115 | 13 |
| 14 | 45 | 5 | 70 | 11 |
| 15 | 0 | 0 | 16 | 4 |
| 16 | 0 | 0 | 1 | 1 |
| Total | 65,099 | 170 | 267 | 37 |

For each of the 65,269 supports every choice of nonnegative site weights of total one has an admissible half of unordered weight at most 1/50. A homomorphism aggregates capacities within each target site. Any target half can be pulled back in a constant proportion on each fibre; every occupied source edge maps to a target edge, so its unordered edge energy is bounded by the target energy. Apply the established unrestricted Vega13 result from release/all-weightings/Vega13-equality.md or the degree-free Andrásfai theorem from Andrasfai-all-indices-degree-free-equality.md. Their equality and stability conclusions can also be used on the stated target under their respective hypotheses.

## Exhaustive certificate

The program records all sixty maximal supports admitting a Vega13 map, including one explicit map on each. It finds exactly fifty minimal obstructions to that target. On the remaining supports it finds fifteen inclusion-maximal additional maps to Γ4. Every support has been classified by descending size, using restrictions of previously verified maps or exhaustive finite-domain search with exact arc consistency. Positive maps are checked edge by edge. The combined residual family has 65 minimal supports, all of size twelve. The program enumerates all 1,090 proper three-colorings of these minimal supports with a fixed first vertex colored zero. None makes the cyclically oriented graph acyclic.

For the last implication, the standard Γd model has sites 0,…,3d−2 and edges at circular distances between d and 2d−1 inclusive. Color a site a by floor(a/d), reading colors modulo three. Each color class is independent. For a directed edge from color 0 to 1 or from 1 to 2, the local remainder modulo d is nondecreasing. From 2 to 0 it strictly increases because the wrap length is 3d−1. A directed cycle visits that last transition, making it impossible. Thus every homomorphism into any Γd would pull back an acyclic cyclic three-coloring. The obstruction census rules out all d at once.

## Maps which preserve arbitrary three positive fibre sizes

An injective graph homomorphism permits additional edges between occupied sites and preserves the capacity at each occupied site exactly. Thus a certificate limited to three positive values on a source of a fixed size may be pulled back from a same-size denser target. Every site in the image receives just one original capacity. This separate computation searches every injective assignment into original Vega16 and all strictly denser marked residual types of the same size. The complete checked maps are in marked-support-embedding-certificate.json. Noninjective maps play no part in this reduction.

Seven of the 37 marked residual graph types have a graph-isomorphic Vega16 realization. Fourteen in total have a same-size Vega16 realization after permitting additional edges. Seventeen strict same-size edge-containment relations hold between distinct marked graph types. Following these relations, which strictly increase edge count, leaves the following original marked masks for an independent physical proof once the corresponding three-positive-size Vega16 statements are available.

| Occupied sites | Sufficient additional marked masks |
|---:|---|
| 12 | None |
| 13 | 24063, 24559, 31615, 31727, 32747 |
| 14 | 24575, 31743, 32255, 32639, 32751, 32763, 63999, 65515 |
| 15 | 32767, 64511, 65023, 65519 |
| 16 | 65535 |

The full marked mask is already the sixteen-occupied-site theorem. Thus seventeen proper representative certificates suffice to extend the arbitrary-support, three-positive-value result from Vega16 to this marked graph. The unrestricted-weight claim proved by the homomorphism census above concerns the 65,269 supports. The remaining transfers preserve any established weight predicate invariant under this injective relabeling.

Run both programs in this directory. Each reconstructs its mathematical packet and compares the result with the committed JSON.

    node verify-marked-host-supports.mjs
    node verify-marked-support-embeddings.mjs
