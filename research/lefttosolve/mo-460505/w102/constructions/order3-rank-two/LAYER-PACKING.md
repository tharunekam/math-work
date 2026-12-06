# Layer packing in the residual rank-two order-three model

Conditional on the regular ternary translation model on F3^7 with (v,k,m)=(2187,3,27), and the remaining order-three Jordan type (3,3,1). Use CHART-NORMAL-FORM.md at 6ec4d66f23bcb0a4ef6802dbf18b2231bacc4136. This does not resolve MO 460505. No constructive interval or W124 assignment is touched.

## Layer reduction

Write a label c=(a,z), a in A=F3^2, z in F3, and let D_(t,z) be the three subsets of A comprising the labels at height z in the three cells v of chart t. Write d_(t,z) for the sum of these three cardinalities. In a fixed layer, differences of distinct labels with equal v avoid directions Q intersect A and [t]; distinct triples within a cell avoid sums 0,-t. Labels in the three different cells avoid sums 0,-t+b,-t-b, where b=(-t2,t1). These are the exact cap conditions within the layer. They follow directly from the normal form, or by constructing the 81 physical orbit points (h_A,j) in the layer.

For a cross-chart triple of projective t representatives t_i,t_j,t_k, use the nonzero coefficients lambda with sum lambda_l t_l=0. Only levels with sum lambda_l z_l=0 can interact. For such a choice, the exact cross-chart forbidden sums in A are the 27 relations in CHART-NORMAL-FORM. For each pair of selected orbit labels in charts i,j, the forbidden mask in the third chart has at most three orbit labels. The mask is obtained by enumerating the physical points of the pair and determining the unique third physical point using the signed linear dependence. An independent implementation derives the same mask from the cell-index corrections.

A common translation of all three cells by an element of A preserves local layer conditions (the triple sum changes by 3a=0). Normalize each of the first two chart layers independently by taking the smallest 27-bit mask among its nine common translates. The first two chart directions are independent. The two translations extend to one linear map T -> A; adding this linear map to h_A preserves the cap and all the cross-chart conditions. Consequently the third (and fourth, if present) layer must range over ALL masks, not merely their normalized representatives. This gives a complete finite domain without duplicate translations of the first two charts.

## Exact layer and triple bounds

Every layer has at most six labels. The normalized domain sizes, by layer size 0 through 6, are:
- type X (one forbidden projective direction in A): 1,3,36,219,621,621,108;
- type Y (two forbidden directions): 1,3,33,162,324,216,54;
- type Z (three forbidden directions): 1,3,30,108,135,81,27.

The three Q representatives in the pinned normal form, with chart order (0,1),(1,0),(1,1),(1,2), have type sequences YYZZ, XYYY, XXXX. These were verified by both the physical-orbit and symbolic enumerations. There is no locally admissible seven-set; the former recursively enumerates all admissible subsets, and the latter enumerates the three cell masks from their independent nine-point domains.

For two specified layers in distinct charts of sizes a,b in {4,5,6}, and any third chart with compatible heights, the maximum size c of a third layer is bounded by this universal table (rows a and columns b):

| a / b | 4 | 5 | 6 |
|---|---:|---:|---:|
|4|5|4|3|
|5|4|3|3|
|6|3|3|3|

For every normalized pair the verifier takes the complement of its forbidden mask and enumerates all submasks, testing against the complete third-chart local domain. The 36 ordered choice rows (three quadrangles, six unordered chart pairs, two remaining charts) comprise 30,776,922 normalized pairs. The two independent implementations agree on every exact maximum. In particular every compatible triple has at most 15 labels: if at least two sizes are >=4 apply the table to the largest two, otherwise use the individual bound six. In the YYZZ case, a triple containing both Z charts has at most 13 labels, as does the YYY triple of XYYY. These refinements follow by applying the exact rows to the largest two layers, including each possible choice of pair.

## Four-chart sections and equality

For any linear map ell:T->F3, the g-invariant hyperplane U_ell={h3=ell(t)} has fixed part A and contains exactly |Q intersect A|+3 sum_t d_(t,ell(t)) shorts. The four selected heights satisfy all four cross-chart dependences. If the four layer sizes are sorted descending, their sum is at most 18. Indeed if the second size is >=5, the third and fourth are at most three by the table, so the sum is at most 6+6+3+3. If the second size is <=4 and the first is six, no two other sizes can both be four (the 6,4 row bounds the third by three). Thus the total in this case is at most 16. If the first size is at most five and the second at most four, the sum is at most 17. Hence equality 18 occurs only for (6,6,3,3).

The equality profiles are particularly restricted:
- YYZZ: the two size-six charts must be the two Y charts.
- XYYY: one of the size-six charts must be X.
- XXXX: any chart pair is initially eligible.

For each of the three quadrangles and six pairs of size-six charts the exact four-chart equality enumeration fixes the first two masks up to their independent common translations, forms the allowed third and fourth domains of size three, and tests the two remaining chart triples directly. It examines 105,705 normalized pairs and retains 180 four-layer assignments: 18 for YYZZ, 54 for XYYY and 108 for XXXX. For every eligible pair there are exactly 18 assignments, all passing all four triple constraints; every other pair has zero. Thus equality is possible in the layer relaxation. This is a complete finite catalogue modulo the two independent translations, not a complete cap or host geometry. No equivalence between different remaining masks is claimed.

The resulting unconditional bound within this symmetry model is |S intersect U_ell| <= 54+|Q intersect A| for each of these nine invariant hyperplanes. In the equality case the explicit 180-normalized-pattern catalogue is the next exact frontier. It can be regenerated by the verifier. The further local extension test over the other two heights of each chart independently did not exclude any of the 180 patterns by total chart capacity. It deliberately omits simultaneous cross-chart conditions involving the other heights. The unrestricted cap and host problems remain open.

## Replay and provenance

- Physical orbit source: verify-layer-packing.mjs, commit 12b04c470e6082a79bc9f60f57153fa855d9f4b3, blob 0e056cd85e9be5c73d3c9fbff440b682b427cfd1. Executed without assertion failure, 30,776,922 pairs.
- Symbolic independent replay: verify-layer-packing-symbolic.mjs, commit 4486c98b1b51db5970facd563b8e7e54b7af00eb. All 36 exact rows agree; no numerical approximations or time limits in the algorithm.
- Four-layer equality replay: verify-four-chart-layer.mjs, commit ef03d0f8fc540f0aba854ded534f0c2a4e74440e, blob 8e994611e0e8e946e06e21f29487affc549df8d9.
- Local extension diagnostic: verify-saturated-layer-extension.mjs, commit 7bd4194ab7063d22b5e781ecfd91bda717abd594, blob 76c7886761ea5fe4d86eb23e75fcaf9cfd6a497d.

All are standard JavaScript, executable by node; no external dependencies. The first Python exploration scanned complete third domains naively and timed out after four rows; an optimized submask implementation subsequently completed all 12 ascending chart triples. The two published JS replays cover all 36 pair/third order choices and provide the final evidence. No Lean kernel verdict or upstream root filing is asserted.
