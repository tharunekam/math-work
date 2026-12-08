# Explicit labelled-fibre mass optimization

W67 generation 7, independent repeated-fibre construction. Extends two-level-mass-average.md and row-specific-two-pools.md. This is a constructive mathematical lower bound, not a kernel verdict or exact root.

## General coefficient formula

For a fixed admissible physical pattern with repeated root multiplicities s_i and singleton colour set T, use independent uniform joint label coordinates on different physical fibres. For each repeated fibre choose the multiset of labels (or a set when the required map is injective); if a label has multiplicity m, its leading clone coefficient is the corresponding label probability to power m divided by m!. For singleton fibres sum their label probabilities. Multiply the products, retaining precisely the assignments satisfying every repeated-root companion injectivity criterion. This computes the nonnegative rational coefficient of the monomial product x_i^{s_i} product_{j in T} x_j in the mixed-edge leading polynomial; multiply by r! for the normalization of mass-pair-average.md. Distinct multiplicity vectors and physical roots recover these classes uniquely, so their sums do not double count. Multiple maps on a physical fibre must use their actual joint label distribution, not independent marginals unless independence was explicitly chosen. This formula applies at every permitted rank and also to the multiple repeated-fibre patterns in the existing construction. Its full-fibre clique obstruction is unchanged.

Let F be the full-base-plus-mixed polynomial, with the one omitted base edge still included. For positive rational fibre masses w, omit the r colours of smallest mass, minimizing the omitted monomial. The previous self-similar inequality gives

    d(k,r) >= (F(w)-r! min_{|B|=r} product_{i in B} w_i) /
                ((sum_i w_i)^r-sum_i w_i^r).

Unlike the symmetric average, the labelled polynomial retains all individual root and tail identities. Its exact evaluation enables arbitrary rational mass transfers. There is also a simple all-rank local criterion: at equal weights, for any fixed omitted B, let g_i be the derivative of F-r! product_{j in B} x_j. Along e_i-e_j the denominator has derivative zero and the numerator derivative is g_i-g_j. Whenever these differ, a small positive rational transfer from the smaller to the larger derivative strictly improves that fixed construction. The derivative of F at the uniform vector is just the sum of coefficient times exponent. This criterion is for the specified construction, not a global density optimizer.

## Explicit rank-six witness

Use the row-specific two- and three-link pool tables of row-specific-two-pools.md. Partition colours 0,...,8 into successive triples, with colour 9 residual. In each group list outside colours in increasing order. For s=2 use the displayed two-link maps and align common labels on each target as in the earlier replay. For s=3 use the displayed three-link maps, with the two remaining outside colours sharing one type. For s=4, and for the ungrouped root at every s, use the ordinary balanced type partition of the other colours in increasing order (first the double types and then single types). These choices maintain all previous equal-mass counts.

The replay counts each singleton support by explicitly enumerating its injective companion types, multiplying by r!/s!. For the two-repeat classes it enumerates distinct occupied labels in the corresponding partner pools, the singleton support, and the common label when there is an inside singleton. The triple-two and reciprocal triple-three contributions use the disjoint pool counts. All counts are exact with common coefficient scale 2916. It checks each of the eight multiplicity-partition sums against the earlier source, recovers the uniform bound, and independently enumerates all 210 light sets at weights 344/349, recovering the exact previously published average. No numerical approximation is used for optimization comparisons.

The exact selected mass vector is (321, 306, 342, 304, 340, 375, 355, 342, 373, 402), with omitted base edge {3, 1, 0, 4, 2, 7}. The denominator is positive. Along clone sizes divisible by the label moduli this witness gives

    d(10,6) >= 38265602862627255010705/69487513248523058876358.

It exceeds the previous averaged bound by 11668292885943032215266368335711606644526/6954658515632473632775315980430657779565053. The explicit best two-level labelled assignment alone already gives 3816432419938547108104/6948759322944610472043. The additional mass search tested 2070 candidate transfers and accepted 18; this is a finite exact heuristic search, not a claim of global optimality or even exhaustive mass optimization. The replay and receipt preserve the actual computation. The physical Lean bridge and registered exact limit remain outstanding.

## Comparison with the stronger existing general lower bound

This improvement is only within the restricted repeated-fibre construction. The worker's already official-verified `FleetHelpers.SidorenkoDensity.sidorenko_density` (source blob 9720e818c74c667525d7f7576c646864b06633f0, verification/sidorenko-density-kernel.json) gives d(10,6) >= 1-(5/9)^5 = 55924/59049, far stronger. The present construction is a labelled coefficient/mass optimization step, not an improved best known global bound. A productive next direction is applying these counting techniques to an admissible refinement of the cyclic construction rather than treating the restricted numerical bound as globally competitive.
