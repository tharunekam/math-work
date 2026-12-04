# Independent review of the qualitative A382837 density proof

The argument in `a382837-density-candidate.md` proves that the set of positive integers satisfying n−χ(n)>φ(n) has a natural density. The argument below also gives density at least 1/210. This is a handwritten review of the stated qualitative assertion. The precise registered target and prior publication status require separate verification.

## Approximation

Truncating the normalized alternating reciprocal-divisor sum A at divisors d≤T incurs at most the first omitted reciprocal, uniformly for both ordinary integers and the random prime-valuation model. If there is no omitted divisor the error is zero. For P=φ/n the product tail error is nonnegative and bounded by the sum of 1/p over omitted selected primes. Its sample mean over 1≤n≤X is at most the sum of 1/p² for p>T, since the frequency of multiples of p is at most 1/p. The same expectation bound holds in the random model. The finite tests are periodic and their laws agree by the Chinese remainder theorem. It follows by the Lipschitz inequality that sample averages of bounded Lipschitz functions of D=1−A−P converge to the product-space expectations.

## Conditional separation

For a hypothetical atom of mass η, first fix R so that two distinct primes at most R are selected outside an exceptional set of probability <η/8. Independence and divergence of the reciprocal-prime sum justify this. Then choose a single C using E log S = O(log Y) and Markov, where S contains the entire valuations up to deterministic Y. The resulting good exposures have complement of measure <η/4 uniformly in Y. No random cutoff is selected and no independence with the atom event is assumed.

For a good exposure, A(S)≥1−1/q, with q the least prime divisor of S. The presence of another prime r≤R gives P(S)≤(1−1/q)(1−1/r). For p>S the two divisor blocks give an exact change in D with absolute value at least 1/(2Rp). The shell probabilities for no selected prime in (Y,Z], and for a unique valuation-one prime in (U,V], tend respectively to 1/(C+4) and log((C+2)/(C+1))/(C+4). This follows from Mertens' estimates and the exact ratio Pr(v_p=1)/Pr(v_p=0)=1/p.

Conditioning even on the entire exposed shell leaves the valuations beyond Z independent. The alternating-sum error relative to its finite representative S or Sp is ≤2/Z, regardless of the size of Sp. The two objects have identical divisor tests up to Z. The totient error has conditional expectation at most 1/floor(Z). Markov's inequality at scale 1/(RV) makes the error probability tend to zero uniformly, since V/Z=Y⁻². For fixed t, whichever of the two shell alternatives is separated from t therefore excludes the atom with probability bounded below by a positive constant on every good exposure. Finite-coordinate conditional expectations converge in L¹ to the indicator of the atom. Its intersection with the good exposures has measure at least 3η/4, contradicting that convergence. Thus the limiting distribution has no atoms, and approximation of the indicator of D>0 gives existence of the density.

## A direct explicit lower bound

For any multiple n of 210, P(n)≤(1−1/2)(1−1/3)(1−1/5)(1−1/7)=8/35. If 4 divides n, its first seven divisors are 1,2,3,4,5,6,7. Their odd alternating partial sum gives A(n)≤319/420, so D(n)≥1/84. If 4 does not divide n, its first six divisors are 1,2,3,5,6,7, and its seventh divisor is at least 9 because 8 does not divide n. The next odd partial sum gives A(n)≤4/5−1/7+1/9=242/315. Since 8/35=72/315, D(n)≥1/315. Every multiple of 210 therefore qualifies. This conclusion follows directly from the finite divisor calculations and makes no claim to priority.

The proof gives existence and this lower bound. It does not establish a proposed numerical value near 0.08; any registered requirement involving a specified numerical interval would need separate analysis. No Lean check or public submission is part of this review.
