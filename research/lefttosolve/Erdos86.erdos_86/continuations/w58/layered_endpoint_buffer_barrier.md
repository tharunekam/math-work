# Layered endpoint barriers: sparse full-face conflicts force a macroscopic buffer

This strengthens the paired-endpoint precedence obstruction: even adaptive small blocks and a small set of buffered directions cannot in general connect two prescribed covered half-density endpoints while staying in their rowwise hybrid cube. It is an endpoint-geometric obstruction, not a density barrier or a solution to Erdős 86.

## Construction and exact distance

Let k >= 2, d = 2^k, n = d+k, K=2^(n-1), E=nK. Index the first d ("data") coordinates by F_2^k. The k remaining coordinates specify a selector z in F_2^k. Inside selector layer z, use the perfect pairing i <-> i+z for z != 0; at z=0 use the fixed nonzero difference z0 (take z0=1). At each pair {i,j}, retain exactly one of its directions according to the parity of the data bits outside the pair, with the lower-index direction chosen on even outside parity. This defines A; B switches the chosen direction in every pair in every layer. For both endpoints put a pure outside-coordinate parity row in every selector direction, with arbitrary fixed phase.

Within a layer the paired construction of paired_endpoint_precedence.md gives exactly two edges per data-data square (two opposite in a pair, adjacent or disjoint orientations across pairs), and half the edges in each data row. More precisely, for distinct pairs each direction has exactly one edge in the square, because the transverse flip toggles its row; the two edges are necessarily adjacent. A selector square has exactly one edge in each selector direction that it uses. A mixed data-selector square has exactly one edge in the selector direction; its data direction need not have exactly one. Thus both graphs are square-free, cover every square, and have exactly E/2 edges. On each data row the two endpoints are exact complements of each other on the K physical edge sites.

For S,T disjoint subsets of the data coordinates take the B rows in S, A rows in T, pure parity rows in the remaining data directions, and the common selector rows. Write c0(S,T) for the number of edges of the z0 matching crossing S and T. Put C=2^(d-3). The exact number of full squares, and also the exact number of empty squares, is

    F(S,T) = C ( |S| |T| + c0(S,T) ).

Indeed a square within a data pair is a conflict only when the two rows have different endpoint labels, one A and one B. In such a crossed pair half its 2^(d-2) squares are full and half empty, because outside-pair parity is balanced. Each unordered cross pair occurs in exactly one nonzero selector layer and additionally if paired at z=0. Every other square is nonempty and nonfull, either because it has a pure parity direction, or because its directions are in different pairs and each supplies exactly one edge, or because it is an unchanged pair. The full squares are physically edge-disjoint: within a layer the pair-internal faces for one pair are vertex-disjoint, and distinct pairs use disjoint edge directions; different layers have disjoint data edges. Consequently the exact minimum symmetric-difference distance from the hybrid to any square-free graph is F(S,T): every full face needs a deletion and deleting one physical edge per full face suffices. In particular for a binary mask (T=complement S), balanced masks have distance at least d^2 C/4 = (d/(16n)) E. A balanced mask's full face fraction is O(1/n), as the total number of full faces is at most (d^2/4+d/2)C while the total geometric face count is n(n-1)2^(n-3).

## Arbitrary small-block paths and robust bottleneck

Consider ANY square-free path from A to B, not necessarily using endpoint or parity rows, in which each step changes at most b data rows (selector rows may change freely). For an intermediate graph H give each data row its closest endpoint label (ties A). Write S for rows labelled B and T for its complement. Because the corresponding endpoint hybrid has F(S,T) disjoint full data faces, the rowwise nearest-endpoint edit distance

    D(H) = sum_i min( |H_i symmetric_difference A_i|,
                      |H_i symmetric_difference B_i| )

is at least F(S,T). This remains true ignoring all selector edges. The mask cardinality starts at zero and ends at d, and changes by at most b at each step. At its first crossing of d/2, |S| lies between d/2 and d/2+b-1. For b <= d/2 the distance is therefore at least C(d^2/4-b^2). For b=o(d), this is (1/16-o(1))E. No chosen ordering or adaptive grouping into sublinear blocks avoids this physical-edit bottleneck relative to the entire binary hybrid cube.

It is robust for A',B' whose total physical symmetric-difference edit count from A,B is e=o(E). Keep the nearest-original-endpoint labeling. At the starting endpoint, every data row labelled B has distance at least K/2 from A, since A and B are complementary, so at most 2e/K=o(d) such rows occur. The end analogously has at most o(d) A labels. A balanced crossing still exists for b=o(d). Every rowwise hybrid of A',B' differs from the corresponding original hybrid by at most e edges in total; the triangle inequality transfers the barrier with additive loss at most e. This uses arbitrary square-free endpoints A',B', not just deletions.

## Exact buffer-width tradeoff

For a labelled path, a data row is either exactly its A' row, exactly its B' row, or arbitrary (a buffer). Let S,T denote final and initial labels, respectively. If the actual graph is square-free, the full faces of the original S/T hybrid with both directions in S/T must have lost a tagged physical edge in A' or B'. These faces use disjoint tagged physical edges even across all ordered pair witnesses: in a layer each original pair face has only one occupied endpoint direction in A and the other in B. The buffer rows cannot affect these faces. Hence

    C |S| |T| <= e.

For any integer 1 <= q <= d-b+1, consider the first stage at which at least q data rows carry B' labels, assuming each step changes at most b labels and the initial labels are all A'. At that stage q <= |S| <= q+b-1, |T| <= floor(e/(Cq)), so the number of buffers is at least

    max(0, d-q-b+1-floor(e/(Cq))).

In the unperturbed construction, the very first B label forces every remaining data row to be a buffer or B; the peak buffer count is at least d-b. It is exactly d-b for 1 <= b <= d: buffer d-b rows with pure parity in steps of size <=b, switch all b remaining rows simultaneously, then restore the buffered rows to B. No intermediate contains both A and B data labels, so it is covered and square-free with unchanged density. In the robust case e=o(E), e/C=4dn(e/E)=o(d^2). Choose q=max(1,ceil(sqrt(e/C))) (for large d with b=o(d) this is in range). Then every such path uses (1-o(1))d buffers simultaneously. The exact label-based bound also applies to nonmonotone paths; if original and edited endpoint rows coincide, one can treat labels as explicit choices. The arbitrary-row nearest-hybrid result above requires no labels at all.

The buffer-width and edit-distance obstructions do NOT establish a cardinality loss: pure parity rows have the same size as endpoint rows here, and the two-pass parity path is neutral and covered. They rule out a proof that would infer small buffer width or proximity to binary hybrids merely from a small conflict-face fraction, even with covered endpoints, balanced rows and adaptive blocks. Any application to hypothetical superhalf global extremizers must additionally use actual global optimality or exploit other intermediate row choices.

## Replay scope

The companion script constructs literal Q6 and Q11 endpoints, enumerates every binary data mask, verifies full/empty formulas and physical disjointness, constructs minimum-deletion repairs and scans their actual faces. It tests all ternary masks for d=4 and a deterministic sample of 192 for d=8, literal endpoint deletions, and the one-row parity bridge with its nearest-endpoint distances. The asymptotic argument is written mathematics; the replay is finite and is not a Lean theorem or an unrestricted root proof.
