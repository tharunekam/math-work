# All band permutations in orders 67, 68 and 69

Let D_ij=|i−j| on the n ordered sites. For a permutation of the positive distances f fixing zero set A_ij=f(|i−j|) and q=Σ_{d=1}^{n−1}(f(d)−d)²/n². For n∈{67,68,69} the signed-kernel and permutation calculations prove

    log(per A/per D) ≥ q/256.

The identity realizes equality. The numerator n²q is even, since its parity is Σ(f(d)−d)=0. Any nonidentity has q≥2/69²>.0004.

The numerical work begins from the actual signed first-cofactor arrays, matched to the independent natural permanent and per-order summary. The normalized natural permanent is at most 1.192674616417 on these three orders. Natural-scale, Fourier, signed eigenvector, transport and moment estimates were recalibrated across all nine orders 61–69 to allow later individual orders to use them. The conclusions below cover precisely 67–69.

For q≤.013 the 41 local cells have remaining normalized slope at least .033019. Nine contiguous conditional shells then cover [.013,.0204]. Each uses the checked dual prices for all three orders and 36 bins for the variance. The lowest remaining slope is .000613, in q∈[.02038,.02040] and squared-change fraction [.54,.55]. The program verifies no even value of n²q falls in (.0204,.02049); this arithmetic step is checked separately for each of the three orders.

On [.02049,.054] the 177 closed direct intervals use the connected labelled expansion of the normalized permanent through degree 10, 12, 13 or 14. Additional nonnegative graphs, the centered diagonal dumbbell estimate, and the centered mixed-string theta estimate are proved in reflected-kernel-comparisons.md. Global and row assignment moments are evaluated with a common permutation at each order. The adjusted lower bound, including the retained capacity gain less q/256, is at least 1.1930425. The measure of the worst interval is not used. The weighted two-column-block estimate covers [.054,.126], with minimum 1.1963964. At q≥.126 the endpoint capacity chain and the earlier global universal scale estimate suffice.

Run `node cutoff-67.js natural-profile/profile.json` in the W853 asymptotic research directory. The default input comprises the nine full cofactor records in cutoff-61-full-lag-cache.json and their independent arithmetic summary. The normal entry regenerates both local and global permutation assignments, all input-range checks, and the results reported above. The files below remain part of the earlier order-70 archive for the reused assignment, label-count, raw geometry, and trial infrastructure.