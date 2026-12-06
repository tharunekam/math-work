# Simultaneous saturated invariant sections

Conditional on the regular ternary translation model (2187,3,27) and an order-three linear symmetry of Jordan type (3,3,1). Inputs: CHART-NORMAL-FORM.md and LAYER-PACKING.md (e253a9393132540077739404feff23bb6eb2c006). This does not settle MO 460505 and changes no constructive reservations.

## Proposition

Any two distinct saturated sections U_ell (sum of their four orbit-layer sizes equal to 18) have the same unordered pair of size-six charts. Consequently at most two of the nine sections U_ell can be saturated.

For a saturated section the sizes are (6,6,3,3), and the previous exact classification retains 18 normalized configurations per eligible chart pair. The quadrangle representatives Q of types YYZZ, XYYY, XXXX have respectively 18, 54, 108 normalized configurations in total.

## Exhaustion of two sections

Subtract the first height functional from h3. This linear shear fixes H pointwise, commutes with g, and places the first section at height zero in every chart. A shear h_A -> h_A + L(t), for linear L:T->A, independently normalizes its two size-six masks, since the two chart directions are independent. The remaining sections must not be independently normalized. For the second section enumerate all eight nonzero height functionals, with heights (x,y,x+y,2x+y) in F3. It shares exactly one layer with the zero section. Expand its normalized configurations by all 81 linear shears L; these are calculated from the two independent shifts in its large charts. The expansion is a complete catalogue, of respective sizes 1458, 4374, 8748. Join the first normalized configuration and the second expanded configuration on equality of their one shared 27-bit mask. This checks every possible pair, up to the allowed common normalizations, without assuming any cap extension.

The union contains seven assigned layers. Test all within-chart pair conditions involving Q, within-chart triples and the 36 cross-chart triple/height incidences. A second replay instead constructs the actual points of PG(6,3), with fixed Q, and for every distinct selected pair rejects if either the sum or difference projective direction is also selected. These checks are equivalent for a cap, and the latter does not use cross-layer forbidden masks for its final predicate. The results agree:

| Q type | Joined | Passed | Joined sharing a six-layer | Passed sharing a six-layer | Joined sharing a three-layer | Passed sharing a three-layer | Passed with different size-six chart pairs |
|---|---:|---:|---:|---:|---:|---:|---:|
| YYZZ |1944|540|648|324|1296|216|0|
| XYYY |5832|864|1944|648|3888|216|0|
| XXXX |11664|792|3888|648|7776|144|0|

Thus among 19440 normalized joins, all 2196 surviving partial unions have the same pair of size-six charts in both sections. The survivors are only necessary conditions, not full caps.

## No third saturated section

If three sections were saturated they would all have the same pair of large charts, by the pair theorem. Each chart has at most 12 labels, hence at most two height layers of size six. A section is determined by its heights on the two independent large charts. Three distinct sections therefore use two distinct six-heights in both charts, consuming all 24 labels in those charts. Their three height pairs form three corners of a two-by-two grid. The other two chart heights are the two independent signed sums of the large-chart heights, up to nonzero scalar factors. Write the three corners as (a,b),(a+d,b),(a,b+e), where d,e are nonzero in F3. In one signed sum, the three values are distinct; in the other, exactly two are distinct, because e equals d or -d. Each of the resulting small-chart layers has size three. The two small charts together would then have at least 3(3+2)=15 labels. This requires at least 39 labels, whereas the model has exactly 36. Contradiction.

## Reproduction

- Layer-mask replay: verify-two-saturated-sections.mjs, commit 8fd470ddfe9d669bb2a2d4c5961ca83a88ac7ffd, blob f4f2a012997cd3d5589d6024a68b51751366913b.
- Independent direct physical final predicate: verify-two-saturated-sections-physical.mjs, commit 29a12aafedbf1b832f1ebcbf8d4bc87de67a0296, blob 4ece15556342428161c33820ea06ea5b1e2d5ff9. This version also tabulates the size-six pair classes and asserts that no passed row has different pairs.

Both complete executions returned the displayed exact counts and both committed sources were read back byte-for-byte. They share the previously verified single-section catalogue construction, but use different final cap predicates. Run either with Node, no dependencies. The geometric pair theorem and its combinatorial corollary do not resolve cases with zero, one or two saturated sections, nor do they imply a root theorem or Lean kernel acceptance.
