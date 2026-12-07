# Physical half selectors on the pole cone 298

Let the sixteen sites have the original Vega adjacency matrix A, with the eight Wagner sites first, the six exterior cycle sites next and the two poles last. For nonnegative site weights w, put W = ∑w. A half is a vector h with 0 ≤ h ≤ w and ∑h = W/2. Its unordered edge mass is hᵀAh/2.

The first-level pulling pyramid for facet 8 has 1,271 original generators, including apex 541. The exact certificate `pole-298-inner-faces.json` extends the documented 1,263-ray cone to all but six of those generators, with no positive weights discarded. The six excluded indices are 11466, 11468, 11469, 11471, 11473 and 11474. In particular, four complete second-level pulling pyramids of linear rank sixteen fall inside the enlarged cone.

| Second facet | Original generators |
| --- | ---: |
| 43 | 330 |
| 44 | 577 |
| 45 | 633 |
| 46 | 684 |

The 243-ray pyramid of second facet 20 also satisfies the same bound, including generators 11471 and 11474. Its original apex pair is 541 and 11476. Using a third apex 11470 and recursively pulling opposing faces gives 243 internal cuts. Of the terminal regions, 292 belong to the 1,265-ray cone. The other 560 carry a combined 2,555 rational physical selectors. These have 197,630 diagonal and mixed comparisons, counted once per unordered generator pair in each local region.

For a local region with rays v, write Mᵥ = ∑ᵢvᵢ. Every positive ticket t in its certificate assigns each v an integer vector z(t,v) between 0 and 2v with coordinate sum Mᵥ. Its probability is its positive integer multiplicity divided by the sum of all ticket multiplicities. For every pair u,v of generators, the physical certificate verifies

    25 E[z(t,u)ᵀ A z(t,v)] ≤ 4 Mᵤ Mᵥ.

For w = ∑ᵥ cᵥv, cᵥ ≥ 0, use the genuine half h(t) = ∑ᵥ cᵥ z(t,v)/2. Expanding its quadratic energy and summing the verified inequalities with weights cᵤcᵥ gives E[h(t)ᵀAh(t)/2] ≤ W²/50. Some ticket attains this bound. The 1,265-ray predecessor retains its original positive-semidefinite comparison, and each extension law preserves the predecessor's exact marginals.

Run `node verify-pole-298-inner-faces.mjs` to reproduce the 1,265-ray result and its four complete subpyramids. Run `node verify-pole-298-subdivisions.mjs pole-298-20-physical.json.gz` to reconstruct the original cone, independently enumerate every opposite facet and replay every actual serialized selector of the 243-ray result. The source derives the 14,367 primitive original rays from the reduced guards and verifies the guard reduction by its nonnegative dependence proofs. The tree checker tests shapes against actual intersections and ensures each genuine opposing facet occurs exactly once. Scaled edge products, probability sums and all quadratic comparisons use integer arithmetic. The packed 243-ray certificate is SHA-256 `704b6beeb92a76d04fa277bdbdb10efaf2c3e12f3ac77f3e6dd5155ff506d878`.

The independent spatial subdivisions have since certified five additional entire rank-sixteen children beyond the four inherited ones. The full original inner list is 1,4,6,7,20,21,39,40,41,43,44,45,46. Coverage at this checkpoint is nine of these thirteen children. Each integer comparison below is for one unordered generator pair within a new physical terminal region.

| Second facet | Generators | True cuts | Inherited terminal regions | New terminal regions | Actual policies | Integer comparisons |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 486 | 751 | 875 | 1,927 | 9,216 | 1,143,917 |
| 6 | 282 | 154 | 216 | 316 | 1,061 | 176,190 |
| 7 | 471 | 472 | 623 | 1,186 | 5,153 | 675,490 |
| 20 | 243 | 243 | 292 | 560 | 2,555 | 197,630 |
| 41 | 471 | 807 | 1,134 | 2,725 | 9,187 | 1,300,153 |

The strengthened child-6 file uses 1,120 policies on the same subdivision and supplies the explicit quadratic margin in the exterior coordinate. Separately, the rank-fifteen intersection with boundary row 29 has 656 generators and a full independent proof, through 629 cuts, 920 inherited regions, 1,668 new regions, 2,193 policies and 747,505 integer comparisons. For all of the displayed children and this boundary the exact equality criterion is a complete balanced physical pentagon. The additional physical equality files carry 1,638 controls for child 1, 110 for the strengthened child 6, 597 for child 7, 9 for child 20, 89 for child 41 and 183 for boundary 29.

To replay the complete regional claims, pass each deposited `pole-298-...-equality.json.gz` to `verify-pole-298-equality.mjs`, listing any previously used region before one that inherits from it. The verifier binds each supplementary file to its exact physical predecessor.
