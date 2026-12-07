# Three sites exposed by a donor prime

This refines the residue reassignment in [research PR 483](https://github.com/tharunekam/math-work/pull/483). A scheduled research handoff on [PR 481](https://github.com/tharunekam/math-work/pull/481#issuecomment-7493168634) supplied the two positive size profiles and their finite matching census. Below are short proofs of both positive statements and an explicit sharpness example for the next smaller profile.

Let an interval of H integers have a fixed set of prime rows and a reserve of k distinct odd prime rows, every reserve prime exceeding √H. Removing the reserve leaves k distinct anchors U. Each prime in the reserve separates the residue classes of U. This separation follows automatically for a maximizing cover with a tight reserve: one row covering two anchors would free another row for the adjacent new site. Remove one more row (the donor) and suppose this exposes exactly three further distinct sites d₁,d₂,d₃. For each site d, form a bipartite graph between reserve primes p and anchors u, with edge (p,u) if p divides d−u. It is a matching. Each p has at most one possible u by separation. A nonzero difference with absolute value <H cannot have two of the reserve primes as divisors.

If the three graphs have disjoint edges, one of each color with pairwise different row and anchor, assign each chosen prime the indicated anchor class, then assign unused primes to unused anchors. This restores coverage of all three sites after removing the donor. Thus a maximizing cover excludes any size profile which always supplies such a choice. In the following proofs an edge is a directed arrow from its row index to its column index once the largest color has been identified with diagonal arrows on indices 0,1,2,3. A common index at opposite ends does not constitute a conflict; only common row or common column does.

## Three matchings of sizes at least 3,3,4

Truncate to exactly these sizes. Suppose that there is no rainbow matching of size three. Fix the four-edge matching on the diagonal. Any disjoint pair of arrows from the first two colors must together meet all four diagonal edges. Every arrow of those two colors has a disjoint mate in the other (one arrow can block at most two in a matching of size three). Consequently every arrow uses two distinct indices in {0,1,2,3}.

If one of the small matchings contains reciprocal arrows i→j and j→i, every arrow in the other matching must be supported on the complementary two indices: an internal arrow meeting both reciprocal arrows by row/column would have to be a loop, and an arrow compatible with just one would have to be on the complement, making it compatible with both. There are only two complementary arrows, too few for the other matching. The first matching is therefore a directed 3-cycle or a directed path of length three. A compatible pair from the two colors must have four distinct indices. For the cycle 0→1,1→2,2→0 no off-diagonal arrow can conflict with or complement each of the three. For the path 0→1,1→2,2→3 the sole such arrow is 0→3 (directly inspect the twelve off-diagonal arrows). Neither case supports three arrows in the other color. A disjoint triple exists.

## Two matchings of size four and one of size two

Fix one four-edge matching on the diagonal. Each arrow r→c in the two-edge color has a disjoint mate in the other large matching. Hence it is internal and r≠c. Delete row r and column c from the diagonal and the other four-edge matching. If there is no rainbow triple, the residual matchings every pair of whose opposite arrows meet must each have size two. Their arrows must be the two distinct perfect matchings of the same 2×2 square. Indeed one arrow blocks at most two arrows of a matching, and an arrow meeting both independent diagonal arrows can only be one of their two cross arrows.

The other four-edge matching must therefore swap the two indices complementary to {r,c}. Apply this to both arrows of the small color. Two swaps belonging to a single matching have identical or disjoint supports. In the latter case the four-edge matching swaps both complementary pairs and actually contains the small arrows; deleting an arrow's row and column would then leave three edges, a contradiction. In the former case the small color is r→c,c→r. The other four-edge matching interchanges the complementary indices and must use both rows and columns r,c (otherwise a deletion would lose only one edge). Its remaining two arrows cannot be the small arrows; they are r→r,c→c.

There are six such abstract obstructions, indexed by an unordered pair {r,c}. In actual congruence matchings the two large colors would share both diagonal edges. The two distinct reserve primes for r,c would then each divide the difference between the two distinct exposed sites corresponding to these colors. Their product exceeds H and the difference has absolute value <H. This is impossible. Thus any three donor-site degrees dominating (2,4,4) also free the donor.

For the finite census, every arrow with a disjoint mate in the other small color must have two endpoints on the four-edge diagonal. An arrow with no disjoint mate must intersect both arrows of the other color (whose size must then be 2), so both of its endpoints are again internal. Thus enumerating a 4×4 board with the third matching fixed loses no obstruction for the profiles considered. The exact counts are:

| Sizes | Ordered pairs against fixed diagonal | Lacking a disjoint triple |
|---|---:|---:|
| 3,3,4 | 9216 | 0 |
| 2,4,4 | 1728 | 6 |
| 2,3,4 | 6912 | 48 |

## Three sites with three available pairs apiece

The same arithmetic excludes **every** obstruction when all three matchings have size at least three. This extends the preceding (3,3,4) result by lowering its largest required degree to three. Truncate to exactly three edges in each color. Normalize the third matching to the three diagonal edges on indices 0,1,2. In any obstruction, every edge e of either of the first two matchings has a disjoint mate in the other, since e can meet at most two edges of a matching. A disjoint pair must together cover the three fixed diagonal edges. If e has neither endpoint among the diagonal rows and columns, its mate cannot cover the three diagonals. Thus every edge in the other two colors has at least one old endpoint. Six edges can introduce at most six further rows and six further columns. Relabel them independently into indices 3,…,8.

This reduces the claim to a fixed 9×9 board with three old labels and no edge having two new endpoints. The verifier generates all 5,538 three-edge matchings by increasing edge index and disjoint row/column masks. It compares **every one of the 30,669,444 ordered pairs**; it makes no symmetry identifications. For each edge of the second color it tests whether any edge of the first and any diagonal complete a disjoint triple. Exactly six pairs fail. In every failure two entire colors coincide. In fact one may choose which two colors agree, and the remaining three-edge matching on their common rows and columns is one of the two cyclic derangements. Distinct true donor sites can share at most one edge. Consequently all congruence profiles dominating (3,3,3) free the donor, and the obstruction at (2,3,4) below shows how losing a single pair at the smallest site changes this inference. A second fresh-label search independently produced the same coincident-color classification. The executable census is an exhaustive finite proof of the board assertion; there is currently no Lean kernel receipt for it.

## A primorial example attaining the obstruction at 2,3,4

Use all primes through 613 on the inclusive interval [0,930] of length 931. Reserve primes in order are (31,37,41,43), each greater than √931. Take anchors (62,370,328,602), donor prime 3 with residue zero, and three newly exposed sites (432,930,0). The 107 other fixed residues are listed in the JSON certificate (the verifier counts them from the actual prime list). Their surviving sites are exactly those seven integers. Restoring the donor covers exactly the three additional sites. Each reserve prime separates the anchors. Assigning all four reserves residue zero then covers the entire interval.

The genuine residue matchings are as follows, with row and column numbering starting at zero.

| Site | Available (row,anchor) |
|---:|---|
| 432 | (0,1), (1,0) |
| 930 | (0,0), (2,3), (3,2) |
| 0 | (0,0), (1,1), (2,2), (3,3) |

After removing the donor, every possible cover using the fixed rows and four reserves must send the reserves bijectively to the four anchors; each anchor is uncovered and each prime can reach at most one. Test all 24 permutations, crediting every donor site hit, including coincident hits by one row. Eighteen permutations miss one extra, two miss two, and four miss all three. Thus the donor cannot be freed by any choices of the four prime classes. This is an actual full primorial cover with a specified fixed remainder. The example establishes sharpness for that local reassignment inference; global maximization over all residues remains a separate question.

## Reproducibility

Run `node verify.cjs` from this directory. It enumerates all three abstract profiles, regenerates the full prime list by trial division, enumerates all 931 sites, verifies the actual matching edges and tests all 24 reassignment permutations. The finite example and its arithmetic obstruction are independent of any Lean or prime-distribution theorem.
