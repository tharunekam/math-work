# Positive lower laws for the largest selected primes, including a single prime across a gap

Suppose the law of Y=Σ B_p log(p/(p−1)), with independent Bernoulli probabilities 1/p, has finite positive derivative L at y. Condition on Y∈y+I/H with I a bounded nondegenerate interval. Write u_i for the decreasing exponents log p/log H of the selected primes p≤H and set u_0=1. Define

    κ=40/59,    α=30/43,
    f(r)=9/100 for κ<r<α, and f(r)=1 for α<r<1.

For every fixed k, the conditional law of the first k successive ratios r_i=u_i/u_(i−1) dominates, in the limit inferior against nonnegative continuous compactly supported tests in (κ,1)^k away from the interfaces, the measure

    ∏_{i=1}^k f(r_i) dr_i.                                      (1)

The statement also holds for the prefix window. The estimate is a lower bound; it specifies no equality on a step in (κ,α). In particular the highest selected prime can land beyond the previous critical gap without any other selected prime in a higher band. For κ<a<b<α its conditional probability of landing in (a,b) has liminf ≥0.09(b−a). This applies to a single largest mark. The high-multiplicity Fourier theorem in dense-prime-bands-beyond-a-gap.md gives a separate exact law on its stated restricted configurations.

## Short-interval lower bound

Baker, Harman and Pintz, *The difference between consecutive primes, II*, Proc. London Math. Soc. 83 (2001), 532–562, last page, prove a lower bound (9/100) x^0.525/log x on the number of primes in (x,x+x^0.525] for all sufficiently large x. https://doi.org/10.1112/plms/83.3.532 . Tiling from the left gives density ≥9/100−o(1) times length/log x in intervals of length x^(0.525+δ) or greater and o(x). The last partial tile is negligible. On intervals of length ≥x^(17/30+δ) the Guth–Maynard short-interval prime number theorem gives density 1+o(1), as in stopped-prime-group.md. Both statements are uniform with fixed margins.

For dyadic p∼Q_i the map w(p)=log(p/(p−1)) converts an interval of width proportional to 1/Q_(i−1) to one of prime length comparable to Q_i²/Q_(i−1), with Q_0=H. The two thresholds on r_i are exactly 1/(2−0.525) and 1/(2−17/30). On a compact ratio region in either range, the corresponding uniform lower constant is f(r_i)−o(1).

In detail take a fixed smooth dyadic prime weight ψ≥0. Against a fixed nonnegative compact test W of the translated and scaled displacement, the normalized inverse-prime sum has the following lower bound, where K(s)=ψ(1/s)/s on s>0 and zero off its support:

    Σ_p ψ(p/Q_i)/(p−1) Q_(i−1) W(Q_(i−1)(t−w(p)))
      ≥ (Q_i/log Q_i) [ f(r_i) K(Q_i t) ∫W − o(1) 1_compact(Q_i t) ].

This follows by inner step approximation and tiling the inverse intervals; the Jacobian and prime weight vary by o(1) across each step. To iterate lower estimates without a signed-error difficulty, take the positive part of the lower profile. For any fixed small ε it dominates any fixed continuous nonnegative minorant of (fK∫W−ε)_+ once the scales are large. Iterate these fixed minorants a finite number of times and then let ε↓0. The integrals approach the desired integrals by dominated convergence. The same argument applies starting with an interior approximation to an interval indicator. Ordinary short-interval upper bounds are not needed to propagate a negative uniform error.

## Prescribing actual top ranks and all the voids in between

Take small, mutually disjoint, ordered open bins B_1,…,B_k for the exponents u_i, with closures in the indicated ratio region, and write v=inf B_k. Require exactly one selected prime in each B_i and none elsewhere in (v,1]. For an independent, unshifted full residual law let E_0 mean that every mark in (v,1] is absent. The mixed window probability is exactly

    Σ_{p_i∈B_i} (∏ 1/(p_i−1)) Pr(E_0, Y+Σ w(p_i) ∈ y+I/H).

The equality follows by reinserting the designated distinct primes; the base event already forbids all of them. There is no overcount. The residual law with E_0 is common to all tuples. At the coarsest dyad Q_k it has the local limit

    Q_k Pr(E_0, Q_k(Y−y) ∈ ds) → v L ds

on compact tests. To see this, use the previously proved conditional Poisson process on exponents greater than α at the window scale Q_k. The lower endpoint v log H/log Q_k lies above α for a sufficiently narrow bin B_k. The upper endpoint is log H/log Q_k. The limiting void probability equals the quotient of the endpoints, namely v. Moving endpoints cause no extra term: along a subsequence the endpoints converge and interval inclusion plus absence of endpoint atoms squeezes the probabilities. This also gives uniformity in the dyads. Reflection of the local coordinate leaves the same limit.

Apply the positive lower kernel successively and finally this residual limit. Smooth dyadic subdivision, using ∫K(s)ds=∫ψ(v)dv/v and a partition of unity, yields at least

    v ∫_(B_1×⋯×B_k) ∏ f(u_i/u_(i−1)) du_i/u_i

for the normalized liminf. Interior partitions may discard boundary dyads. For k fixed they exhaust each open box; equivalently use a slightly smaller box first and then enlarge. For disjoint top-rank boxes the counted events are disjoint, including when their lower cutoffs differ, since their actual top-k vectors lie in the specified boxes. Refine boxes and approximate a nonnegative compact test from below. The lower endpoint v tends uniformly to u_k. In ratio coordinates u_k∏du_i/u_i=∏dr_i. This proves (1). Restriction away from r_i=1 and the two transition values can be removed for the integrated lower bound by monotone exhaustion. The same bounded-event conclusions hold in the prefix by the o(1/H) window comparison of stopped-prime-group.md.

## Improved conditional entropy and denominator obstruction

Follow consecutive selected primes while r_i>κ (the equality boundary can be discarded in a lower bound). Deleting the first j such primes and applying separation to the remaining label gives log m/log H≥Σ_{i≤j} u_i+u_j−o(1) for each fixed j. At an empty prefix the previous bound is 1−o(1). For each fixed depth and away from critical boundaries these follow from stopped-prime-group.md. At a nonattained rational the same estimates hold for the actual reduced denominator d, outside a power-negligible set and an arbitrarily small exponent loss, by bridged-prime-congruences.md since κ>1/2. They extend to the full-law window as in the preceding stopped-group paper. Only fixed depths are needed before passage to limits.

Along an accepted prefix the gain at step i is 2u_i−u_(i−1)>0. The sum of these gains through the last accepted step telescopes to Σu_i+u_last−1. Apply (1) separately to each nonnegative increment on paths reaching i, sum through any fixed cap, and then increase the cap. Let

    Z=∫_κ^1 r f(r) dr = [1−α²+(9/100)(α²−κ²)]/2,
    V=∫_κ^1 f(r) dr = 1−α+(9/100)(α−κ).

The limiting conditional entropy of the prefix labels, measured in units log H and taken as a liminf, is bounded below by

    Σ_{i≥1} Z^(i−1)(2Z−V) = (2Z−V)/(1−Z) = 0.285103758136754… .

The analogous normalized expected log denominator at nonattained rational centers has lower bound one plus this number. Here one uses that the negative log conditional mass of a prefix label is log m−log H+O(log log H) on the prefix window. The increment over 780/2749 is greater than 0.00136. These are necessary conditions at a proposed positive derivative. The behavior of top ranks across arbitrarily large gaps remains open.

## Alternative numerical input

The published BHP and Guth–Maynard inputs give the exact value 2723757/9553564 above. The argument itself accepts any piecewise lower density for short intervals. If one invokes Runbo Li's Theorem 2 (arXiv:2308.04458v8, author table at https://runbolicarey.com/assets/downloads/The_number_of_primes_in_short_intervals_and_numerical_calculations_for_Harman_s_sieve.pdf ), the six input exponents 0.520 through 0.525 in increments of 0.001 allow respective constants 0.004, 0.075, 0.134, 0.169, 0.209, and 0.249. Use each constant above the corresponding ratio 1/(2−θ) and below the next threshold, with the final constant used up to α. Strict margins absorb the ε in Li's theorem. The same exact integration then gives 0.2877260504790037… and the smallest allowed step ratio is 25/37. This refinement relies on the preprint's sieve estimates. The accompanying verifier separately records the published-input fraction and the fraction with these additional inputs; it does not recheck either external sieve computation.
