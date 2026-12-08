# Unequal-mass averaging of repeated-fibre constructions

W67 generation 7, independent construction lane. Extends the exact equal-mass coefficient calculation in c696e11a4d42bace1b42b701c0088f2aab5aedf6. No use of the foreground's signed finite, stationary, or upper-bound work. Mathematical lower bounds only; the root and official physical Lean bridge remain open.

## All-rank mass perturbation

Fix n=k>r>=3. On n colours take the complete r-graph minus one r-set. Keep any specified collection of the previously admissible repeated-fibre mixed patterns, using fixed type maps, fixed uniform label distributions inside each fibre, and the full-fibre injectivity criterion. Put an internal optimal K_k^r-free family in each fibre. The omitted base r-set may be chosen independently of every mixed pattern: an all-distinct clique would project onto the entire n=k colour set, and every other forbidden clique is excluded by the full-fibre argument (or internally). This is the same proof for unequal fibre sizes.

For positive rational masses x_i with sum n, take fibres of sizes x_i t with t through multiples of all denominators and of all label moduli (so that each label class has its prescribed population). Keep the same selected pattern classes. Each mixed pattern has an asymptotic edge coefficient which is a homogeneous degree-r monomial in the x_i with nonnegative rational coefficient: for each compatible label-set tuple and singleton labels, the number is a product of binomial coefficients of the individual label populations; taking the leading t^r term gives the stated monomial. The same holds for multiple label coordinates with a fixed uniform joint distribution. Unaccepted patterns may be omitted. Let F(x) denote r! times the sum of these mixed-edge coefficients and the full all-distinct base coefficient (before deleting an edge). Write F_0=F(1,...,1), N_0=F_0-r!. The internal contribution is d(k,r) sum_i x_i^r, using the existing limit as each x_i t tends to infinity. Thus for every omitted r-set B,

    d(k,r) >= [ F(x) - r! prod_{i in B} x_i ] / [ n^r - sum_i x_i^r ].

The denominator is positive since there are at least two positive masses. The numerator here contains only the already counted explicit patterns, not an optimal mixed family.

Choose an ordered pair (i,j) of distinct colours, put x_i=1+e, x_j=1-e, all others 1, with 0<e<1 rational. Omit a base r-set containing j and not i, possible because n>r. Its weight is 1-e, independent of the pair. Every denominator is the same,

    D(e)=n^r-(n-2)-(1+e)^r-(1-e)^r.

Hence the largest of the n(n-1) lower bounds is at least their average. This does not mix edges from incompatible constructions.

For a monomial with exponent vector a=(a_1,...,a_n), sum a_i=r, its mean multiplier under the ordered pair choices is exactly

    M_a(e) = ( sum_i (1+e)^a_i * sum_j (1-e)^a_j
                   - sum_i (1-e^2)^a_i ) / [n(n-1)].

This depends only on the multiplicity partition, not on the individual fibre identities or type maps. If F_lambda denotes the total of the uniform coefficients at multiplicity partition lambda (including the full base), the new lower bound is the explicit rational expression

    [ sum_lambda F_lambda M_lambda(e) - r!(1-e) ] / D(e).

The ordered-pair average for each unordered pair of exponents a,b is at least (1-e^2)^min(a,b): factor out that common power and use ((1+e)^|a-b|+(1-e)^|a-b|)/2 >=1 by the binomial theorem. Bernoulli gives at least 1-min(a,b)e^2. Since min(a,b)<=ab for nonnegative integer exponents and sum_{i<j} a_i a_j <= r(r-1)/2 (as sum_i a_i^2>=r), the average multiplier is at least 1-C e^2 with C=r(r-1)/(n(n-1)). Therefore the averaged numerator is at least N_0+r!e-C F_0 e^2. For any positive rational e<=min(1/2,r!/(2 C F_0)), this is at least N_0+r!e/2. Also D(e)<=n^r-n, by the binomial theorem, and N_0>=0. Consequently every such uniform construction with free choice of the omitted base edge admits a strictly better explicit lower bound:

    d(k,r) >= [N_0+r!e/2]/(n^r-n) > N_0/(n^r-n).

This is not an optimality statement for the global Turan density. It uses arbitrary permissible multiplicity patterns and is restricted to a base with n=k and flexible omitted edge. It works independently of whether the equal-mass construction used balanced or heterogeneous type maps.

## Rank six numerical improvement

Use the explicit row-specific witness of row-specific-two-pools.md at n=k=10,r=6, unchanged type maps and designated patterns. In units of r! times the coefficient of t^6, the full base and the mixed classes have the following uniform totals, counting all three groups and the residual colour:

| multiplicity partition | coefficient F_lambda |
| --- | ---: |
| 1,1,1,1,1,1 (full base) | 151200 |
| 2,1,1,1,1 | 306000 |
| 3,1,1,1 | 75600 |
| 4,1,1 | 9600 |
| 2,2,1,1 | 6560 |
| 2,2,2 | 80 |
| 3,2,1 | 5980/9 |
| 3,3 | 80/27 |

The single-repeat totals are 10*(360*85), 10*(120*63), and 10*(30*32). The two-repeat 2,2,1,1 coefficient is 2160*(66+39+66+27+21+27)/81=6560. The 2,2,2, 3,2,1 and 3,3 coefficients are 2160/27, 2160*(97+105+97)/972 and 2160/729. These are the exact previously counted disjoint classes, with no unverified additional pattern used. At e=0 the numerator after removing one base edge is 14822660/27, as before.

With arbitrary rational e the numerator of the mean lower bound is

    N(e) = 14822660/27 + 720e - (3926260/81)e^2
                         - (378704/81)e^4 - (16/243)e^6,

and D(e)=999990-30e^2-30e^4-2e^6. In particular e=1/135 gives

    d(10,6) >= 100944670656035866723/183871557109834045533
            > 1482266/2699973.

The gain is 5464173760723653007/2042996871047366079917163. Fibre sizes are proportional to 136,134,135,...,135, with the omitted base set containing the smaller fibre and excluding the larger. The averaging argument proves existence of at least one of the 90 ordered assignments with this bound, without identifying the optimizing pair. The common denominator is the same for every assignment. No numerical maximization or claim of global optimality is needed.

The replay verifies the exact factorized pair-sum identity and quadratic estimate across ranks 3 through 12, and recomputes the rank-six expression in integer arithmetic. It has 5360 partition/parameter cases and 784380 ordered pair evaluations. See mass-pair-average-replay.js and mass-pair-average-receipt.json. This is a mathematical proof with an exact arithmetic check, not an official Lean compiler receipt. The registered limiting-density question remains IN_PROGRESS.
