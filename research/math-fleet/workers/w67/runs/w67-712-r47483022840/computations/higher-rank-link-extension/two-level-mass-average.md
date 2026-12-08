# Two-level fibre-mass averaging with all omitted-edge colours light

W67 generation 7, independent repeated-fibre lower-construction lane. This extends mass-pair-average.md (afaf737dfd0deff5d0390cc7221f5df21f3d6222) without changing any of its admissible mixed edge classes. It is a mathematical lower bound, not an exact evaluation of the registered root or a Lean compiler receipt.

## General formula

Let n=k>r>=3 and let F(x) be the degree-r nonnegative coefficient polynomial from mass-pair-average.md, including the full all-distinct base before omitting an edge. Its uniform value is F0; write F_lambda for the sum of its coefficients of multiplicity partition lambda, and N0=F0-r!. The same full-fibre exclusion argument applies to arbitrary positive rational masses with sum n; the omitted base edge is freely selectable.

Set L=n-r, H=r. For any rational q>L choose B uniformly among the r-subsets of [n]; assign x_i=(q-L)/q when i is in B, and x_i=(q+H)/q otherwise. The masses sum to n, since rL=(n-r)H. Omit the base edge B itself. Every choice has omitted-edge weight ((q-L)/q)^r, and the common positive denominator after multiplying by q^r is

    D_q=(nq)^r-r(q-L)^r-(n-r)(q+H)^r.

For an exponent partition a=(a_1,...,a_n), padded with zeroes, the exact unnormalized mean multiplier is

    T_a(q)=[z^r] product_i ((q+H)^a_i + z(q-L)^a_i).

Indeed, each term in the coefficient chooses exactly the r light colours; all other colours are heavy. Thus the maximum of the admissible constructions is at least their average, yielding the explicit rational lower bound

    d(n,r) >= ( sum_lambda F_lambda T_lambda(q)/choose(n,r)
                         - r! (q-L)^r ) / D_q.

No averaging of incompatible hypergraph edge sets is used: the average is of real lower bounds sharing a denominator. The formula extends to all permitted ranks and all previously admissible fixed pattern collections. It includes omitted-base selection and correct internal self-similar contribution.

The first-order mass variation of every averaged monomial is zero: each coordinate has mean displacement (-L)r/n+H(n-r)/n=0. The first-order gain from the omitted edge, in the normalized numerator as a function of e=1/q, is r! r L e. For 0<e<=1/n, the absolute higher-order terms of any degree-r mass monomial, or of (1-Le)^r, are bounded by C e^2 where C=n^2(2^r-1-r): expand the r linear factors; each coefficient of degree j is bounded by choose(r,j)n^j and n e<=1. Hence the numerator is at least N0+r!rL e-C(F0+r!)e^2. Taking e positive rational no larger than min(1/(2n),r!rL/(2C(F0+r!))) gives strict improvement over N0/(n^r-n), since convexity of t^r gives sum x_i^r>=n, and the denominator remains positive. This does not claim to dominate every one-pair perturbation; the following instance does.

## Explicit rank-six improvement

Keep the eight exact coefficients from mass-pair-average.md, including full base. For n=10,r=6 we may use shifts -2,+3 (divide L,H by 2). Use q=346: six light fibres have integer size 344t and four heavy fibres 349t, with uniform internal labels as before. The denominator is (3460)^6 -6*344^6-4*349^6. The exact average over the 210 light sets gives

    d(10,6) >= 53408688133628446409411/97282630521224546608602

which strictly exceeds the previous 100944670656035866723/183871557109834045533 by 722435415407821919081733931583606419/73611147134478287250127208676709764598662. At least one of the 210 assignments attains this bound. We do not assert a global optimum or identify its specific assignment. The integer q was selected by exact comparison of q=300,...,390, not a global optimization.

## Reproducible arithmetic

two-level-mass-replay.js uses integer coefficient dynamic programming, checked against explicit subset enumeration in 498 partition/parameter cases (28172 subset evaluations), and confirms the vanishing first derivative in each. It independently enumerates all 210 assignments for the selected rank-six parameter. The committed JSON is the actual return value of the executed replay. No compiler result is asserted. The root remains IN_PROGRESS.
