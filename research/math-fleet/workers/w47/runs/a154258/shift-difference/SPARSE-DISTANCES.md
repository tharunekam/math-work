# How often can two inputs share a prime?

Write S for the set of shifts F_s + F_t² with s,t at least 2 and at least one Fibonacci term odd. Let D be the set of positive absolute differences of two shifts in S. Exactly the positive distances in D permit two inputs to share a single odd prime. A difference x+d=y gives the two inputs 3+x and 3+y, and subtraction gives the converse for any common prime.

## Counting all possible differences

The finite reduction in NearDifference.lean represents each d ≤ H in D by two shifts with linear index at most 2K and square index at most K whenever K ≥ 6 and H < F_(K−3). There are at most (2K+1)(K+1) pairs of indices even if one counts indices 0 and 1 and ignores parity. Orient the witness to make the larger shift second. Mapping the ordered pair of index pairs to its truncated difference proves

  |D ∩ [1,H]| ≤ ((2K+1)(K+1))².

The bound F_(2j+2) ≥ 2^j follows by induction from the Fibonacci recurrence and monotonicity. Thus for j ≥ 1 and H < 2^j we may use K=2j+5, obtaining

  |D ∩ [1,H]| ≤ ((4j+11)(2j+6))².

In particular D has natural density zero. Taking j=1+floor(log₂ H) gives O((log H)^4) differences up to H. The positive gap 98 is the first exception to simultaneous use of a fixed prime, and almost every positive gap also forbids it.

## Simultaneous prime separation in any fixed length progression

Fix L ≥ 1 and let E_L(H) comprise the positive steps d ≤ H for which kd belongs to D for some 1 ≤ k ≤ L. For every such step the finite set [1,L] × (D ∩ [1,LH]) contains a pair (k,e) with d=e/k. Consequently

  |E_L(H)| ≤ L · |D ∩ [1,LH]|.

Each d outside this exceptional set works for every starting input n: all n, n+d, …, n+Ld have pairwise disjoint sets of admissible representing primes. Indeed a shared summand between positions i<j would give the forbidden difference (j−i)d. This is unconditional even if an input has no prime representation. Whenever all L+1 inputs do have witnesses, their L+1 primes must be distinct. With L fixed the proportion of positive steps satisfying the separation condition tends to one.

The inequality is also effective when L depends on H. For example L=⌊H^(1/2)⌋ gives O(H^(1/2)(log H)^4) bad steps and therefore a proportion tending to zero, with every good step supporting progressions of length tending to infinity uniformly in the starting input.

SparseDistances.lean expresses the finite inequalities and the all-translates implication. Its kernel check depends on NearDifference, FiniteGap98 and LeastGap98. The counting proof itself uses only the finite reduction; the other modules supply the standard Attained definition and its link to underlying primes.
