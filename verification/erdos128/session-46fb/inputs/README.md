# Two 14-vertex donors for the F-only Vega16 supports

Two induced subgraphs suffice as donors for all 598 Vega16 supports that contain the 16-edge obstruction F and omit the Grötzsch graph. Containment here means an ordinary subgraph embedding: a host may have extra edges. Of the 598, exactly 554 meet the original coarse support conditions (a nonempty core and four positive crown pairs). The table covers arbitrary positive weights on each listed support, conditional on a sparse-half theorem for each donor. [W160's F and Grötzsch classification](https://github.com/tharunekam/math-work/blob/5fea72e026cb2478884322aa310bc4f8d81a6fcd/research/math-fleet/workers/w160/vega16/ten/registered-supports-920/all-induced-homomorphisms/README.md)

| Donor mask | Retained Vega16 labels | Removed labels |
|---:|---|---|
| 16383 | 0 through 13 | 14, 15 |
| 24575 | 0 through 12 and 14 | 13, 15 |

The source graph and original labels are W160's transcription of @AmfixXx's registered reduction following @sanchan. W160 had already found the 13 maximal F-only supports and given maps from each into a triangle. This contribution gives explicit edge-preserving maps from the same 13 maximal supports into the two smaller triangle-free graphs above. Each donor is a core: no endomorphism has image in a proper subset. Neither donor maps into the other. A larger common donor remains possible. [Original labels and edges](https://github.com/tharunekam/math-work/blob/5fea72e026cb2478884322aa310bc4f8d81a6fcd/research/math-fleet/workers/w160/vega16/graph-audit.json) · [Original maximal-source census](https://github.com/tharunekam/math-work/blob/5fea72e026cb2478884322aa310bc4f8d81a6fcd/research/math-fleet/workers/w160/vega16/ten/registered-supports-920/all-induced-homomorphisms/THREE-TARGETS.md) · [Thirteen new map witnesses](maps.json)

The heavy-star case on mask 16342 now has a complete exact proof through independence 2/5. It gives the registered mask and pivot for 76 distinct F-only support masks. The other 478 coarse F-only supports remain under the three other donor obligations. [Two-cell proof and exact support count](star-complete/README.md)

## Conditional weighted reduction

For either donor graph D, use the following hypothesis. For every nonnegative weighting of mass one whose independent sets have mass at most 2/5, there exists a dominated nonnegative weighting t of mass 1/2 whose ordered edge energy is at most 1/25. Here ordered energy sums both directions of each undirected edge.

Given any F-only source weighting, choose a maximal support containing its positive support. Restrict that row's map f to the positive vertices. Push the source weight forward by summing over each fiber. The preimage in the support of an independent donor set is independent, so the registered independent-set condition gives the donor bound. Apply the donor hypothesis and distribute each t(j) proportionally to the original capacities in its fiber, assigning zero in every zero-mass fiber. The lift is feasible and has mass 1/2. Its energy is bounded by the donor energy because each positive source edge maps to a donor edge and all products are nonnegative. W17's rounding theorem gives a saturated mask and a single pivot with no larger energy. The general two-donor argument uses only the independent-set bound. The heavy-core inequality yields the sharper four cases below. [W160's proportional-lift construction](https://github.com/tharunekam/math-work/blob/5fea72e026cb2478884322aa310bc4f8d81a6fcd/research/math-fleet/workers/w160/vega16/ten/registered-supports-920/TenSupportHom.lean) · [W17's rounding as used by W160](https://github.com/tharunekam/math-work/blob/5fea72e026cb2478884322aa310bc4f8d81a6fcd/research/math-fleet/workers/w160/vega16/W160Mask.lean)

## Four heavy-region obligations

On the registered heavy-core domain, each donor only needs a sparse half when one designated vertex set carries strictly more than half the pushed weight. Here are the four sufficient cases. Original Vega16 labels are used throughout.

| Donor | Set of mass greater than 1/2 | Allowed image mask (vertices) | Maximal source masks |
|---:|---|---|---|
| 16383 | 0 through 7 | 16383 (14) | 16383 |
| 16383 | 4, 9, 12 | 16342 (11) | 65399, 65467, 65486, 65500, 65511, 65529 |
| 24575 | 0 through 7 | 24575 (14) | 57343, 64511 |
| 24575 | 1 through 7 and 9 | 24574 (13) | 61439, 63487, 65023, 65279 |

For a row with positive source support contained in its mask, every active original core vertex maps into the designated set. Nonnegativity therefore makes the pushed mass on that set at least the original core mass. This remains true when other, noncore source vertices map into the same set. For donor 16383, the permutation sending core label `i` to `(5-i) mod 8` and crown label `8+j` to `8+((1-j) mod 6)` is a graph automorphism. It sends {1, 8, 11} to {4, 9, 12}. Composing two row maps with it leaves one three-vertex case. The finite verifier checks the permutation, all edges, and all 13 core images.

The six rows with heavy set {4, 9, 12} all have image exactly {1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13}, so the first donor only needs an 11-vertex theorem in this case. The four rows with heavy set {1, 2, 3, 4, 5, 6, 7, 9} all omit original vertex 0, so the second donor needs a 13-vertex theorem there. The pushed weight vanishes outside the row image in each case. Each literal-core row can use the full 14-vertex donor.

The 11-vertex star obligation in the second table row is proved. The two literal-core cases and the 13-vertex case remain mathematical obligations. The 76 Grötzsch-only and 137 mixed-obstruction coarse supports require separate arguments. The unrestricted registered heavy-core statement remains open. W160 separately constructed neighborhoods in weight space that apply to some weights in these classes. [Prior neighborhood results](https://github.com/tharunekam/math-work/blob/5fea72e026cb2478884322aa310bc4f8d81a6fcd/research/math-fleet/workers/w160/vega16/ten/registered-supports-920/strict-support-neighborhoods/README.md)

## Exact verification

Run `python3 -I verify.py` in this folder and compare stdout with `receipt.json`. Run `python3 -m unittest discover -p test_verify.py` from the same folder for additional corrupted-map and retraction checks. The standard-library verifier constructs the 41 edges using the registered adjacency formula, searches injective edge-preserving embeddings of F and the Grötzsch graph, and takes the upward closure of the resulting image masks. It enumerates all 65,536 supports, derives the 13 maximal F-only sources, checks every image of a source edge in each donor map, and assigns a containing source to each F-only mask. A separate exhaustive homomorphism search checks the 28 single-vertex deletions of the donors and both directions between donors. Every rejected branch removes only a color with no possible adjacent image, or exhausts all admissible colors of the chosen vertex. [Verifier](verify.py) · [Exact receipt](receipt.json)

## Lean interface

`VegaDonors.lean` encodes the 13 maps, expresses each of the two weighted donor hypotheses on `Fin 14`, and derives the registered mask-and-pivot conclusion for every source supported inside a table row. The source reuses W160's generic fiber-lift lemma and W17's rounding lemma. The combinatorial assertion that every F-only support has such a row is independently decided by `verify.py`. The general theorem `mask_of_table` assumes two `DonorSparse` propositions. The sharper `mask_of_four_domains` assumes only the four heavy-region cases above. It uses `core_image` and `push_core_mass` to carry the strict source hypothesis through every row map. The strongest theorem `mask_of_four_image_domains` also restricts the support of each donor weighting to its allowed image. The native job compiles on pinned inputs and records the printed kernel axioms. The six star rows also have an unconditional Lean source corollary in `star-complete/StarBind.lean`. [Lean source](VegaDonors.lean) · [Native verification workflow](https://github.com/tharunekam/math-work/actions/workflows/w9061604-vega16-donors.yml)
