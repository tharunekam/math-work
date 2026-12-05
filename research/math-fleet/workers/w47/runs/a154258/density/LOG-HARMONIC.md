# Represented integers in a residue class and their weighted harmonic series

Fix a positive modulus M and a residue r. Let S be the set of distinct represented integers congruent to r modulo M. A representation uses an odd prime p and indices s,t ≥ 2 with at least one odd Fibonacci value, exactly as in the upstream statement. A class is supported when one admissible shift c = F_s + F_t² leaves a unit a ≡ r − c (mod M).

## Dichotomy

The class is supported if and only if the nonnegative series over n in S of (log n)/n diverges. Moreover, for each real σ with 0 < σ < 1, the series over n in S of n^(−σ) diverges on supported classes and converges on unsupported classes. These are assertions about the set of integers. Each integer contributes once.

Suppose first that the class is supported. Fix c and a as above. Every prime p ≡ a (mod M) with p ≥ max(3,c) gives the element p+c of S. Distinct primes give distinct elements. As p+c ≤ 2p and log(p+c) ≥ log p, the weight of p+c is at least (log p)/(2p). The sum of (log p)/p over that reduced prime residue class diverges, including when M=1. The pinned Mathlib theorem is ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div in Mathlib/NumberTheory/LSeries/PrimesInAP.lean. Restricting to the tail discards only finitely many terms. Finally log n ≤ n^(1−σ) for all sufficiently large n when σ<1, giving divergence for each indicated exponent.

If the class is unsupported, any prime in a representation of a member of S divides M. Otherwise that representation would provide a unit a. Thus there are at most ω(M) choices for p. For X ≥ 5 the inequalities F_s ≤ X and F_t² ≤ X force s,t = O(1+log X) by the Fibonacci recurrence or Binet's formula. Consequently the number of distinct represented integers ≤ X is O_M((1+log X)²). Multiple witnesses only improve this upper bound. On each dyadic block [2^j,2^(j+1)), the sum of n^(−σ) is at most a constant times (1+j)² 2^(−σj), summable for σ>0. The sum of (log n)/n on the same block is bounded by a constant times (1+j)³ 2^(−j), also summable. This proof includes empty classes. A sharper counting result is already in sparse-count/SharpLog.lean.

## Consequences and scope

For the Dirichlet series with coefficients 1_S(n), a supported class has abscissa of convergence 1: the preceding argument gives divergence below 1 and comparison to the Riemann zeta series gives convergence above 1. An unsupported nonempty class has abscissa 0: it contains infinitely many represented integers by positive/Positive.lean, and its series converges for every positive exponent. In an empty class its series is identically zero. The elementary arguments here leave the value at exponent 1 unneeded in computing the abscissa.

This distinguishes two possible behaviors of a residue class. It does not determine whether an unsupported class exists or prove the universal Fibonacci conjecture. LogHarmonic.lean implements the supported weighted-series implication; the dyadic converse above is a mathematical argument. Lean/Mathlib verification of the new module is tracked independently of earlier green receipts.

## The ordinary reciprocal series and known density bounds

The earlier supported-class density argument gives at least cX distinct represented integers on each sufficiently large dyadic interval [X,2X]. Summing over disjoint half-open dyadic blocks consequently gives reciprocal mass of order log X through X, and logarithmically weighted harmonic mass of order (log X)². The corresponding upper orders follow from summing over all integers. In particular the unweighted reciprocal series diverges precisely on supported classes, using the density argument together with the unsupported counting bound. The Lean candidate here proves the weighted divergence using only the Mathlib theorem for primes in arithmetic progressions. [Earlier density argument](../analysis/LOCAL-DENSITY.md) · [Sharper tails and gap bounds on unsupported classes](../sparse-count/DYADIC-GAPS.md)
