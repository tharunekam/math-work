# A proper extension when the number of pair supports equals n

The complete n-pair extension and its graph corollary were verified in Lean in [W107 run 47488700776](https://github.com/tharunekam/math-work/actions/runs/47488700776). The formal statements are in [EqualPairsConfigurations.lean](EqualPairsConfigurations.lean). Assume n≥8, distinct supports meet in at most one point, and each support has two points or at least three. Fix an injective n-coloring of the heavy supports. For a pair e, L(e) consists of colors avoiding every heavy support meeting e. Suppose the number of pairs is n. Smaller families are treated in [NearFullPairs.md](NearFullPairs.md).

A heavy support *blocks* a pair when it meets it. A pair meets a blocker in exactly one point. For any nonempty set of pairs, missing colors in the union of their lists correspond exactly to the heavy supports blocking them all. A color unused on the heavy supports occurs in every pair list.

## Three blockers at equality

Let F have n−3 pairs and three distinct common heavy blockers A,B,C. Then every ground point belongs to A∪B∪C.

Mark each point with its three membership bits. Edges in F join complementary patterns. Let T consist of the points with at least two bits set. Every edge goes from T to a low point outside T; each low point can occur on at most one edge, because two high points with the same pattern would belong to the same two heavy supports.

There cannot be a point t in all three heavy supports. Such a point would be the unique high point, and every edge would join it to a point outside A∪B∪C. Each heavy support supplies at least two further points exclusive to it, so their union would have size at least seven, giving |F|≤n−7. Thus a point z outside A∪B∪C has no complementary high point, and is not a low endpoint. If |T|≥3 the number of low endpoints would then be at most n−|T|−1≤n−4. If |T|≤2, choose one of A,B,C containing all of T: the two possible high membership patterns each have at least two of the three bits set and therefore overlap. All low endpoints lie outside this chosen heavy support, as does the unused point z. The count is again at most n−3−1. Both cases contradict |F|=n−3, proving the assertion.

For a Lean proof one can reuse the already checked three-blocker cardinal bound on a smaller ground set. If z is outside the union, the preceding triple-point argument shows that z belongs to no pair of F. Remove z, and relabel the other n−1 points by an equivalence with Fin (n−1). The three heavy supports and all pairs retain their cardinalities, incidences and linearity. The three-blocker bound on the relabeled ground set gives |F|≤(n−1)−3=n−4. This relabeling and its equality consequence have not yet been kernel-checked.

## A heavy color available on just one pair

Whenever a heavy line D misses exactly one pair e, color e with the color assigned to D. Linearity and injectivity make this color available on e, and D blocks it on every other pair. Apply the proper n−1 theorem to the remaining pairs with **the original heavy supports and original heavy coloring**. In particular every pair color returned there belongs to its original list, so the reserved color cannot be used. This preserves all heavy colors even if the n−1 theorem uses a repeated color.

## Number of global blockers

**None.** The full union of n pair lists has n colors; tests of size at most n−2 satisfy Hall by [GlobalPairLists.md](GlobalPairLists.md). If Hall fails, a subfamily of n−1 pairs has at least two common blockers. Each misses only the one omitted pair, since no blocker is global. Use the one-pair construction above. If Hall succeeds, use distinct representatives.

**Exactly one, B.** The pair graph crosses from B to its complement. The private-color incidence argument in [NearFullPairs.md](NearFullPairs.md) gives disjoint pairs e,f with a common available color k. Put S=P∖{e,f}.

For every nonempty T⊆S with |T|≤n−4, the list union has size at least |T|+1. Singletons have lists of size at least two. For a star with at least two edges and center u on a heavy support, the union contains at least n−b(u)−1≥d(u)+1 colors. Here b(u) counts the heavy supports through u. If the star center lies on no heavy support, then it is outside B and its leaves lie in B. The only heavy color forbidden at two different leaves is that of B. The list union has at least n−1 colors. For a nonstar containing disjoint pairs, the four-transversal count gives at least n−4 colors; at |T|=n−4≥4 there are at most three blockers, giving one further color. The triangle option is excluded by bipartiteness.

Every T of size n−3 or n−2 already satisfies the weak Hall inequality. A tight test at one of those sizes can be resolved as follows.

* If S itself is tight at n−2, a second blocker D is common to S. Its missed pairs are a nonempty subset of {e,f}. If it misses one pair use the reserved-color construction above. If it misses both, color e and f with its color and give S distinct representatives. The color of D is unavailable throughout S.
* If some T⊆S is tight at n−3, its missing colors give B and two additional blockers C,D. By the equality lemma the three supports cover all n points. The sets of pairs missed by C and D are disjoint: a pair missing both would lie entirely in B, violating linearity. Both sets are nonempty by uniqueness of the global blocker, and their union is contained in the three pairs outside T. Thus one blocker misses exactly one pair, handled above.

If neither tight case occurs, every nonempty T⊆S has at least |T|+1 union colors. Delete k from all lists of S. Hall holds, so give S distinct representatives, and use k on both e and f.

**At least two, B and C.** A third global blocker would imply n≤n−3 by the three-blocker count. The pair graph splits into a possible star at B∩C and a bipartite crossing graph with sides B∖C and C∖B. They are vertex-disjoint. The star admits distinct representatives. The following elementary argument colors the crossing graph at any cardinality.

Write s=|B|, t=|C|, and p=d(x)+d(y) on a crossing edge xy. The pencil surpluses from B and C give 2|L(xy)|≥p+s+t−4, and p≤s+t. Thus the list size is at least the line-graph degree p−2, with a strict inequality whenever p<s+t. If the line graph of a connected component has a strict vertex, process its vertices in decreasing distance from that vertex. Every other vertex has an unprocessed neighbor when colored. The last vertex has more available colors than its full degree.

In a nonempty component with no strict vertex, every edge attains p=s+t. All of its row endpoints have degree t, all of its column endpoints have degree s, and B,C are disjoint. Starting from any edge, these equalities force all of B×C to occur. Choose two rows and two columns of this complete rectangle; such choices exist since s,t≥3. Their four edges induce a four-cycle in the line graph. Color the other edges in decreasing distance from this cycle, always leaving a later neighbor. Each cycle edge now retains at least two colors. To color the cycle, reduce each residual list to two colors. If all lists agree, alternate the two. Otherwise take consecutive vertices with distinct lists, choose a color of the first absent from the second, and color around the cycle away from the second, leaving it last.

For a Lean version the same proof can use finite peeling in place of connected components. In any nonempty remaining crossing subset S the current line degree of xy is d_S(x)+d_S(y)−2. If no list has strict slack, then the full-pencil inequality and the degree bounds force d_S(x)+d_S(y)=s+t at every edge, so S is all of B×C. Thus smaller subsets peel greedily. For the full rectangle, reserve a two-by-two cycle and peel the complement. Its proper subfamilies all have a strict edge. The retained lists on the reserved cycle then have size at least two.

This removes the external list-coloring dependency from the mathematical proof. The local bipartite list-edge-coloring theorem of Borodin, Kostochka and Woodall provides a second proof for the same crossing graph because the lists also dominate both endpoint degrees. The elementary rectangle argument, the extremal cover lemma, and the assembled n-pair theorem are ordinary proofs here. [Theorem 3, JCTB 71 (1997), 184–204](https://doi.org/10.1006/jctb.1997.1780)
