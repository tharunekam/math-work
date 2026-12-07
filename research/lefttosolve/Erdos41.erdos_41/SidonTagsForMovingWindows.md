# The top block cancels, so moving-window compression needs only Sidon tags

Assume one ordinary B₃ row has at least c H^(1/3) sites in some interval of diameter H for every sufficiently large H. There exists one ordinary infinite B₃ row with

    b_n ≤ n³ (log n)^(1+√2+o(1)),

or equivalently B(X)≥X^(1/3)/(log X)^((1+√2)/3+o(1)). This improves the logarithmic exponent 3 in the rank bound of MovingWindowDigitCompression.md. The same conclusion holds if a common finite parent supplies all required scales up to arbitrarily large horizons with a uniform c, by that note's diagonal block compactness. Neither statement assumes that critical windows have a common centre. The premise itself is open in the unrestricted investigation.

The source-dependent top-block observation comes from the 18:18 UTC 2026-12-07 continuation. The proof and regression here are independent of its unattached scratch files. The improved exponent uses the existing infinite Sidon theorem and the following adaptive version of our data/colour encoding.

## Why at most two unmatched indices survive

Use disjoint translated blocks D_j⊂[0,H_j] of size comparable to H_j^(1/3) in the construction of MovingWindowDigitCompression.md, with H_j=R^j for fixed integer R≥216. Equality of two sums of three members with the same multiset of block indices already determines the original sites. Move the blocks to distinct positive scales, placing the data value x=10H_j+d for d∈D_j. This preserves that same-index uniqueness since the three added offsets cancel.

Consider a raw equality x₁+x₂+x₃=y₁+y₂+y₃, and let j be the highest index on either side. Its multiplicity on the two sides must agree. A nonzero difference in multiplicity contributes at least 10H_j in absolute value from the top offsets alone. The difference of the two top-data contributions is at most 3H_j, and the difference from all lower sites at most 33H_j/R. Their sum is strictly smaller than 10H_j. Hence after cancelling the common occurrences of j and any other common block indices, two distinct raw triples with equal sums have disjoint index multisets U,V of the same size one or two. If nothing remained the raw triples would be identical by compatibility.

Let t_j be distinct ordinary Sidon tags. If the sum of the three data values and the sum of the three tags are both equal, the highest-index cancellation leaves an equality of singleton tags or an equality of two-sums of tags. Either case determines U and V including repetitions, which excludes every nontrivial raw collision. Thus equality of the two scalar sums determines the whole triple. The tags need not form a B₃ set.

## A single row with the improved exponent

Cilleruelo constructs one infinite Sidon sequence of counting exponent √2−1. In increasing order its tags satisfy t_j=j^(1+√2+o(1)). Ruzsa obtained the same exponent by an existence argument. See J. Cilleruelo, *Infinite Sidon sequences*, Advances in Mathematics (2014), https://arxiv.org/abs/1209.0326 . Put β=1+√2. The following guard layout accommodates an unspecified subpower error in the tag price while keeping one fixed output row.

In the bit interleaving of MovingWindowDigitCompression.md use L_(−1)=0, L_k=2^(k²) for k≥0; put S₀=0 and S_k=ceil(log₂(1+t_(L_k))) for k≥1. At stage k write the raw data bits in [L_(k−1),L_k), two zero guards, the tag bits in [S_k,S_(k+1)), and two zero guards. Every sum of three input fields fits in its field extended by two bits. Therefore the ordinary raw-data sum and the ordinary tag sum can both be decoded exactly. The preceding argument proves B₃ for all the resulting positive integers, at all ranks simultaneously.

Write l=ceil(log₂(1+11H_j)), so l≥j. When L_k>l and k≥1 monotonicity of the tags gives t_j<2^(S_k), hence the tag field starting there is zero. At most 1+sqrt(log₂ l) tag fields can contribute before the last potentially nonzero data bit. Their total tag width is at most S_(k+1), where L_k≤l, hence at most (β+o(1))log₂ l because (k+1)²≤log₂ l+O(sqrt(log l)+1). The four guards per inserted field have total width o(log l). Thus the encoded integers in block j are ≤C H_j j^(β+o(1)). Taking one block with at least n members and H_j=O(n³), j=O(log n), proves the assertion.

## Exactly when a fixed palette removes the loss

For a fixed finite compatible source, enumerate just the nonidentical raw triples with the same sum. Retain their residual multiset constraints (U,V) from the first section. A colouring φ of the block indices is feasible precisely when the unordered colour multisets φ(U) and φ(V) differ for every constraint. Assign distinct finite Sidon tags to the colours, and use encoded integer Mx+tag with M bigger than three times the largest tag. This gives an ordinary B₃ row if and only if the colouring is feasible. Conversely any bounded numeric tags that avoid all raw collisions themselves give such a colouring, since equality of colour multisets would have implied equality of tag sums.

There is a direct finite graph characterization. For each constraint and each bijection of the slots of U to those of V, at least one matched pair of indices must have different colours. Select one edge from the matched pairs for every such bijection and every constraint. A feasible colouring with at most k colours exists exactly when some selection of these edges gives a k-colourable graph. This is finite even when U or V repeats an index. Uniformly bounded k across arbitrarily long finite critical witnesses gives fixed M, bounded cubic rank price, and by compactness a genuine counterexample to Erdős 41. Establishing such a uniform bound for an actual critical family remains open.

The BigInt regression uses ordinary B₃ parents and planted raw collisions with singleton residuals, repeated lower indices and four distinct lower indices. It checks 2,044 colour assignments by comparing the residual predicate to the actual encoded triple-sum test. The chosen tags are Sidon and explicitly fail B₃, so the checks exercise the saved degree of freedom.
