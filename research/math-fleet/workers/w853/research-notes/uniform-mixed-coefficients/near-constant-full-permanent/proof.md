# A full permanent inequality near equal Toeplitz band weights

For every order n≥2 take a symmetric Toeplitz matrix with zero diagonal and ordered positive band weights s_1≤…≤s_(n−1). The natural order minimizes its permanent among all band permutations, strictly whenever the weighted matrix changes, if

    2(n−1)[(1+ε)^(n−1)−1−(n−1)ε] < 1,    ε=s_(n−1)/s_1−1.

In particular the explicit range ε≤1/(2 n^(3/2)) suffices. Every band may change inside this range. The original [A085807 conjecture](https://oeis.org/A085807) takes s_d=d, which at large n lies outside this theorem's range.

The proof uses the earlier W853 [mixed quadratic coefficient comparison](https://github.com/tharunekam/math-work/blob/018cf4f42e4b59e6a230373af020d76a1a9d71f1/research/math-fleet/workers/w853/research-notes/uniform-mixed-coefficients/quadratic.md), which already handles any pair of ordered nonnegative profiles at all n≥4. The [increment polynomial paper](https://github.com/tharunekam/math-work/blob/018cf4f42e4b59e6a230373af020d76a1a9d71f1/research/math-fleet/workers/w853/research-notes/increment-polynomial/increment-polynomial.md) already proves the full coefficient comparison by finite enumeration at n≤9 and for all transpositions at n=10. It includes the five-site threshold counterexample. The quantitative passage to a full permanent throughout the displayed neighborhood is the assertion here.

Write λ for the number of derangements using a given oriented off-diagonal edge. This number is positive and independent of the edge by simultaneous relabelling of the sites. For the quadratic comparison at n=3 use explicitly 2s_1²s_2 and 2s_1s_2²; at n=2 there is only one possible order.

## A uniform range of arbitrary band weights

Normalize s_1 to 1 and write y_d=s_d/s_1−1∈[0,ε]. Set A=∑_d(n−d)(y_f(d)−y_d). By the threshold comparison, A≥0 and ∑_d|y_f(d)−y_d|≤2A. Indeed each changed threshold removes some distances in its outermost set and inserts the same number of strictly smaller distances. Its L1 distance is twice this number, while its (n−d)-sum increases by at least that number. Sum over increments with their nonnegative sizes and use the triangle inequality. Thus A>0 whenever the weighted matrix changes.

In the expansion of the permanent around flat weights the linear gain is 2λA, and the quadratic gain is nonnegative by the preceding proof. On the cube [0,ε]^n, the total-degree-at-least-three part of ∏(1+y_i) has every partial derivative bounded by J=(1+ε)^(n−1)−1−(n−1)ε. Summing the resulting coordinatewise Lipschitz estimate over derangements bounds the absolute remainder change by

    2λJ∑_d(n−d)|y_f(d)−y_d| ≤ 4λ(n−1)JA.

The asserted strict condition follows. For ε≤1/(2 n^(3/2)), use exp(u)−1−u≤exp(u)u²/2 at u=(n−1)ε≤1/2 to obtain 2(n−1)J≤exp(1/2)/4<1.


## Strictness of the threshold comparison

For additional detail, let S⊆T be two nonempty threshold sets and S_0,T_0 the corresponding sets of the largest distances. Write E_S and d_S for the directed edge count and degree function. In the cited quadratic formula let F_i be the number of completions of two fixed compatible edges on 4−i sites. Strengthen its coefficient estimate by observing F_1/F_0≥1−1/(n−2). From each permutation fixing the additional position, interchange its outgoing image with any of the n−3 other images; the row receiving the original image determines the inverse. This avoids the additional position without introducing any forbidden fixed point. Consequently K=4−2F_1/F_0<3 for n≥5.

Only interior vertices contribute to the change in Z=∑ d_S d_T, since endpoint degrees are constant at a given cardinality. Each interior degree is at most one third of the edge count at n≥4 as proved in the earlier paper. Thus 3ΔZ≤Δ(E_S E_T), even for the outermost singleton. The smaller set S contributes an additional nonnegative term (2F_0−2F_1+F_2)ΔE_S. Any changed set of distances strictly increases its edge count relative to its natural outermost set, the latter being the unique set of that cardinality with the smallest edge count. The quadratic coefficient therefore increases strictly at n≥5 when either marked threshold changes. Equal colors divide both counts by two.

## Independent finite replays

Run `node check-quadratic.cjs`. It counts ordered edge pairs directly from derangements and compares them against the completion formula on all 9,324 nonempty nested threshold pairs at orders 4–9. A second method, `node verify-by-assignment.cjs`, computes the full coefficient vector at orders 2–7 by assigning each threshold color, highest first, to the remaining eligible sites. Its totals agree independently with the earlier binomial-substitution method. The receipts concern these finite checks. The near-constant theorem above is analytic and covers every n.
