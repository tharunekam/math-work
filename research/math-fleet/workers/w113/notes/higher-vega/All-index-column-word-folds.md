# An all-index sparse-half reduction by cyclic subsequences

Let Υᵢ⁰⁰ be the original higher Vega graph, for any i ≥ 2. Its three core classes are A₀,…,Aᵢ₋₁, B₀,…,Bᵢ₋₁, C₀,…,Cᵢ₋₂. Order the core vertices by column and, within a column, by A,B,C. Discard zero-weight vertices to obtain a word W on A,B,C. The eight exterior weights are arbitrary.

**If one of ABCA, BCAB, CABC does not occur as a subsequence of W, the weighting has a sparse half of cost at most 1/50.** Its minimum is exactly 1/50 precisely when the entire positive induced graph is a complete five-cycle blow-up with five equal class masses. This includes every index with at most five nonempty consecutive runs of core colours, even when the runs contain arbitrarily many vertices.

## Original edges and the greedy map

Two earlier/later letters form a core edge precisely when the later is the cyclic successor of the earlier. In original coordinates the three conditions are AⱼBₖ iff j≤k, BⱼCₖ iff j≤k, and CⱼAₖ iff j<k. The core of Υₖ⁰⁰ is the first 3k−1 letters of the infinite word ABCABC… . Its last letter is B.

Select an alignment of the three source colours with A,B,C by a cyclic rotation. An exterior 6-cycle rotation by the same amount sends each core colour’s two exterior neighbours to the correct pair. On an odd rotation interchange the two special exterior vertices x,y; on an even rotation preserve them. This defines an isomorphism of the exterior gadget.

Number the target word positions starting at zero. Scan W from left to right. For a letter of rotated colour c in {0,1,2}, assign the larger of its first possible position c and one plus the largest assigned position of any earlier predecessor-colour letter. With no predecessor use c. The assigned position has residue c modulo three. Every directed core edge goes to a strictly larger position of the required colour. Once all positions are at most 3k−2, this is an actual graph homomorphism on the positive support, including every exterior edge.

This assignment is pointwise minimal among colour-preserving forward homomorphisms with the chosen exterior alignment. Indeed every earlier predecessor joined to the current vertex must map strictly earlier, by the target adjacency formula. The lower bounds used by the scan are therefore necessary, and induction proves minimality.

## Exact obstruction for every target index

Let L be the source colour aligned with target C. The construction fits Υₖ⁰⁰ if and only if W has no cyclic subsequence of length 3k−2 starting and ending in L, with colours advancing by one at each step. In one direction that subsequence requires k distinct target C positions, while only k−1 exist. Conversely, at the first violation of the height bound, the overflowing letter has position 3k−1 and colour C: every new bound is either at most two or one plus an earlier assigned position. Trace predecessors backwards to position 2. Their indices are strictly increasing in forward order and their colours form exactly the forbidden subsequence. This also proves the converse when W contains repeated equal-colour letters.

For k=2 this gives the three four-letter tests in the theorem. Lifting the natively verified Vega13 half through the resulting map gives the inequality for arbitrary weights. Its sharp classification pulls back by the missing-edge argument in 34d7b1dba590b20ecad500757b9942ac235c973e. Adjacent equal letters may be contracted for the subsequence test. If at most five runs remain, one colour has at most one run and cannot start and end its own four-letter pattern.

For the original sixteen-vertex Υ₃⁰⁰, the three analytic tests cover 248 of the 256 core masks and hence 63,488 of all 65,536 full support masks. These are maps with a fixed exterior alignment. Allowing more general maps adds 1,780 further supports to the Vega13 transfer.

## A computable upper bound when some positive mass must be removed

For any target index k, choose an alignment and compute the least weight δ whose deletion prevents the forbidden subsequence. This is a finite dynamic program on matched-prefix lengths 0,…,3k−3. At a letter of weight w one may skip it and pay w, or retain it and advance the greedy prefix-match state if it matches the next required letter. Transitions completing the pattern are disallowed. Induction on the scanned prefix proves the minimum exact. Minimize over the three alignments. The retained vertices then carry a genuine map into the chosen target.

For k=2 let e be the cost of any half for the normalized retained graph, with e≤1/50. Scale that half by 1−δ and add half the weight of every removed vertex. Its total mass is 1/2. The added cross cost is at most δ(1−δ)/4. On the removed vertices the unordered cost is at most δ²/16: a triangle-free graph with nonnegative mass t has energy at most t²/4. For the latter inequality, shift mass between nonadjacent positive vertices to the endpoint maximizing the affine energy until the positive support is a clique of size at most two. Consequently the original minimum is at most

    (1−δ)² e + δ(1−δ)/4 + δ²/16.

For δ=1 the same bound follows by taking w/2. Any computed strict saving on the smaller host can therefore certify a full-dimensional neighbourhood beyond a zero-weight fold.

Run `node verify_column_word_maps.mjs` beside this note. It checks the original-edge preservation and forbidden-subsequence equivalence at 265,716 word/rotation/index combinations and exhausts every original sixteen-vertex core mask. The all-index proof is the induction above.
