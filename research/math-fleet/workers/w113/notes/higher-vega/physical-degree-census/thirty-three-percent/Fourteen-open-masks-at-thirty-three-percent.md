# Fourteen open occupied masks at minimum degree 33/100

Let H be a finite simple graph on n vertices with minimum degree at least 33n/100 and a homomorphism to the original 16-site Vega graph. If the occupied image is any one of 65,522 of the 65,536 labelled supports, then H has exactly ⌊n/2⌋ vertices spanning at most n²/50 edges. Every subset of each covered image is also covered. The fourteen masks still outside this result are

32735, 32766, 32767, 49119, 49150, 49151, 65499, 65502, 65503, 65526, 65527, 65531, 65534 and 65535.

A mask is the sum of 2ⁱ over its occupied physical sites i, numbered 0 through 15. The fourteen masks represent five mutually non-equivalent residual homomorphism classes. For the full template and all its images, an existing theorem applies at minimum degree 83n/250. [Full-template minimum-degree theorem](../Direct-minimum-degree-83-over-250.md)

## The physical support reduction

There are already unrestricted sparse-half theorems on 65,428 occupied masks. For each of 94 of the residual 108, the data give an explicit edge-preserving surjection onto one of ten smaller physical targets. Push uniform mass through the composed map. For every used target site i, choose an original vertex in its fibre. Its neighbourhood maps into N(i), so the pushed mass obeys w(N(i))≥33/100. The use of a surjection verifies this constraint on every site of the target. The target weights are nonnegative and have total one. Their complete feasible region is obtained by clipping the original simplex by these neighbourhood halfspaces. The program checks the given image mask, every image edge and surjectivity for each of the 94 maps. It also checks directly that all subsets of each covered support are covered. [Unrestricted supports and residual list](../../bispo-domains/bispo-domains.json) · [Original homomorphism order](../../residual-homomorphism-order/Residual-homomorphism-order.md)

| Target | Extreme capacities used | Domain |
|---:|---:|---|
| 22015 | 0 | Empty minimum-degree region |
| 22526 | 182 | Complete minimum-degree region |
| 24542 | 271 | Complete minimum-degree region |
| 24543 | 137 | Minimum-degree region with α≤41/100 |
| 24575 | 550 | Minimum-degree region with α≤41/100 |
| 30207 | 0 | Empty minimum-degree region |
| 32731 | 789 | Complete minimum-degree region |
| 56286 | 104 | Complete minimum-degree region |
| 56287 | 120 | Complete minimum-degree region |
| 56319 | 136 | Complete minimum-degree region |

On either of the two restricted target regions every physical maximal independent set is used to cut out α≤41/100. At larger α, Razborov's independent-set inequality gives strict saving until α≥1/2, when an independent half exists. The argument applies to real weights by rational blow-up and continuity. The nine entries other than 32731 use 236,523 integer mixed-cost checks in all. [Razborov, Theorem 3.6](https://arxiv.org/abs/2104.09406)

## All of target 32731

This target has 13 sites and 28 edges. Its closed 33/100 minimum-degree polytope has 789 extreme capacities. Choose an existing vertex a of a face F and cone it to each true facet of F not containing a. These convex hulls cover F by intersecting the ray from a through any interior point with the boundary and taking closures. Repeating this construction below previously chosen apices gives a cover by full polytopes. The certificate contains 364 internal subdivisions and 1,234 terminal polytopes. At every node the verifier reconstructs every maximal proper intersection with a defining equality omitting a, independently of the discovery traversal, and checks that the listed children give exactly this facet set. Its universe is the 13 nonnegative site inequalities and 13 physical minimum-degree inequalities. No auxiliary ray is needed.

At each terminal polytope a positive integer distribution over actual site orders gives feasible half selectors at all its vertices. Use common convex coordinates on the selectors at a mixture of vertices. Their expected cost, relative to 1/50, is a quadratic form in these coordinates λ. The verifier checks each polarized entry after adding nonnegative multiples of signed products uᵢuⱼ. On a mixture these additions are nonnegative squares (Σλᵢuᵢ)². An entrywise upper bound of 99,999/100,000 on the corrected form therefore also bounds the original relative cost at every point. All rounding of ticket counts and square coefficients precedes the integer replay. The 1,234 leaves use 13,281 order entries, 9,044 square terms and 2,798,968 exact mixed entries. The final 46 simplices use separately selected directions on their own vertices. Taken together the ten targets use 3,035,491 exact mixed entries.

## Finite graphs and reproducibility

Pull the certified half back proportionally on the fibres of H. Missing allowed edges can only lower cost. In coordinates scaled to [0,1] on individual vertices, discard any excess above ⌊n/2⌋. Move two fractional coordinates oppositely until one is integral. The induced-edge cost on the segment is linear or concave quadratic, so some endpoint costs no more. Iterating yields the required set of vertices.

Run the replay.py in this directory with Python, NumPy and a C++20 compiler. It rebuilds the ten complete domains from the physical graph, verifies all ordered primitive vertex hashes, reconstructs every node of the pulled cover, compiles the original integer cost checker and verifies each half and each mixed coefficient. The literal selectors, signed corrections and subdivision choices for 32731 are in the compressed physical-pull.json.xz.b64. Its uncompressed SHA-256 is 9ddd7965088ef94c7109b591340ef7a48092d111ef7a5bb93d1fb2257df4eaa8.
