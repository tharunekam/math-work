# Sharpness of the two-color neighborhood density bound for binary words

For a fixed old Ramsey graph, any two admissible extension words have a common red clique of size r=k−2 inside their intersection and a common blue clique of size b=l−2 inside the intersection of their complements. Discarding the internal edge conditions retains at least r common ones and at least b common zeros. For r,b>0 the verified closure inequality gives

    4 n² |F| ≤ 2ⁿ (n+1−r)(n+1−b).

The two opposite monotone closures are crucial. The upward closure preserves the common-one property, while the downward closure preserves the common-zero property. Their uniform measures multiply in Harris's inequality. The first limit of this method is visible already in a family of actual binary words.

## Explicit separated blocks

Take n=4h and split the coordinates into two disjoint blocks of size 2h. Put s=ceil(r/2) and u=ceil(b/2). In the first block require at least h+s ones. In the second require at most h−u ones. Every pair of words in this family agrees at 1 on at least 2s≥r coordinates of the first block, and agrees at 0 on at least 2u≥b coordinates of the second block.

For a single block set pₕ=binom(2h,h)/4ʰ. Symmetry of the binomial coefficients and the maximality of the central coefficient give

    Prob[weight ≥ h+s] ≥ 1/2 − (s−1/2)pₕ

for 1≤s≤h. Write p₀=1. The ratio pₕ₊₁/pₕ=(2h+1)/(2h+2) and the identity

    4(h+1)³ − (2h+1)²(h+2)=3h+2

prove pₕ≤1/√(h+1) by induction. The two block choices are independent. When both displayed factors are nonnegative, the full family's density is at least

    [1/2 − (s−1/2)/√(h+1)] [1/2 − (u−1/2)/√(h+1)].

Consequently, along any sequence with r+b=o(√n) and these divisibility conditions on n, the density tends to 1/4. This includes residual sizes growing logarithmically with n. The constant 1/4 cannot be uniformly decreased by a fixed amount using only the pairwise common-coordinate requirements. The block construction does not assert that the common coordinates form the necessary colored cliques in an avoiding old graph. Any stronger bound that persists at Ramsey growth scales must exploit more structure, such as the internal colors or simultaneous validity against every forbidden clique.

For r=b=1 there is also an exact finite equality example. Fix one coordinate to 1 and a different coordinate to 0, leaving all other coordinates free. Its cardinality is exactly 2ⁿ/4.

## Independent biased attachments and their reflections

Let μ choose coordinate i independently with probability p_i for a red edge. Let ν use 1−p_i at every coordinate. Write U and D for the upward and downward closures of admissible rows. With r,b positive, U and its coordinatewise complement image are disjoint, as are D and its complement image. Thus μ(U)+ν(U)≤1 and μ(D)+ν(D)≤1. Harris's inequality for independent, possibly non-identically biased coordinates gives μ(F)≤μ(U)μ(D) and ν(F)≤ν(U)ν(D). Cauchy–Schwarz for the two-component vectors yields

    √μ(F) + √ν(F)
      ≤ √μ(U)√μ(D) + √ν(U)√ν(D)
      ≤ √[(μ(U)+ν(U))(μ(D)+ν(D))] ≤ 1.

In particular μ(F)ν(F)≤1/16. Uniform coordinates specialize to μ(F)≤1/4. The W16 module ConditionedSelection.lean already verifies positive association for general biased coordinates; applying it to the increasing event U and the complement of the decreasing event D gives the required negative correlation. The reflected bound above is a written derivation.

For an anchor row A∈F, additional information from the graph is retained by counting the red r-cliques inside A and the blue b-cliques outside A. Write c_R and c_B for those counts. A feasible word must select an entire one of the former and omit an entire one of the latter. Under uniform bits these events involve disjoint coordinate blocks and are independent. The ordinary union bound therefore gives

    μ(F) ≤ min(1,c_R·2⁻ʳ) min(1,c_B·2⁻ᵇ).

This conditional bound can be much smaller than one quarter on graphs with few witnesses at the chosen anchor. Deriving such sparsity at infinitely many actual Ramsey scales is an additional mathematical requirement.

The finite calibration in `check_reflected_bias.mjs` tests every binary family on one through four coordinates and every independent coordinate bias in {1/4,1/2,3/4}. It compares 11,520 eligible nonempty-family/bias pairs using only integer arithmetic. For integer masses P,Q of denominator W=4ⁿ, the square-root bound is checked as W−P−Q≥0 and 4PQ≤(W−P−Q)². For the two-coordinate family containing only the word (1,0), biases (3/4,1/4) give μ=9/16 and ν=1/16. Their square roots sum exactly to one. In this example a bound of one quarter on each individual biased measure would fail.
