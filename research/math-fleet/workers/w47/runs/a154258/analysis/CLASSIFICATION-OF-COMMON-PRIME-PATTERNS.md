# Which finite patterns of inputs can share arbitrarily many representing primes?

Let D be a finite set of at least two nonnegative integers with min D=0 and max D=B. Let S consist of the eligible original shifts F_s+F_t² with s,t≥2 and F_s or F_t odd. The odd primes that simultaneously represent every one of n+d, d∈D, are precisely the primes p=n−h with h+D⊂S. The following classification applies to patterns of any size and any diameter.

Write E={0}∪{F_j:j≥2} and Q={F_j²:j≥2}. The following are equivalent.

* There exists c≥0 with c+D⊂E or c+D⊂Q.
* There are arbitrarily large h with h+D⊂S.
* A positive lower proportion of base integers n have a prime simultaneously representing every n+d.
* The number of distinct such common prime summands is unbounded as n varies.
* For every sufficiently large X there are X^(1−o(1)) bases n in [X,2X] for which the largest ⌊c_D log log log X⌋ primes at each of the targets n+d are identical and each represents every target.

When neither inclusion holds, an effective finite rectangle gives the **exact set C** of possible h. For every n the common primes are exactly the odd primes in {n−h:h∈C}. If C is empty the pattern can never share a prime. If C is nonempty the number of n≤X with at least one common odd prime is asymptotic to |C|X/log X, and the number with two or more is O_D(X/(log X)²).

## Reduction of an entire configuration

Take K≥6 with B<F_(K−3). For every h with h+D⊂S choose one eligible index pair for each entry and let t be the maximum chosen squared index. Suppose first t>K. Pick an entry using this maximum, with ordinary term F_s. For each entry with smaller squared index u its shift differs nontrivially from the chosen shift by at most B<F_(t−4). The [near-collision theorem](../shift-difference/DIFFERENCE-REDUCTION.md) forces the shift at u to equal F_t²: the other possible near-collision has zero difference. Every entry at t is already F_t²+F_i. Hence h+D⊂F_t²+E. In particular c=h−F_t² is nonnegative and c+D⊂E.

Now suppose t≤K. If all ordinary indices coincide, h+D is contained in a translate of Q. If two ordinary indices differ, take their larger one to be the maximum s used and let v<s be another. The difference of their ordinary Fibonacci numbers is bounded by B+F_K². Consequently F_(s−2)≤F_s−F_v≤B+F_K²<F_(2K−1), the final strict inequality following from F_(2K−1)=F_K²+F_(K−1)² and B<F_(K−3). It follows that s≤2K. Thus every entry in this remaining case already has an eligible representation in the same rectangle 2≤s≤2K, 2≤t≤K. This simultaneous reduction preserves the actual common shift h, in addition to every pairwise difference.

This gives the finite alternative by testing each possible h in the rectangle against all offsets in D. The template tests are finite as well. The least element c of any embedding lies in the template and its next larger template value is at distance at most B. Adjacent Fibonacci gaps grow as F_(i−1), and adjacent square gaps grow at least as fast. Hence only finitely many c need testing; Fibonacci values through index 2K+1 suffice for all partners since c+B lies below F_(2K+1) for eligible candidates. Translations between supports permit c=0 in E. The rectangle calculation enforces eligibility exactly.

## Construction for both infinite alternatives

If c+D⊂E, choose t≡2 modulo three, t≥5. For every d with c+d=F_i>0, the shift F_t²+c+d has the eligible pair (i,t). For c+d=0 use (2t−2,t−2), by F_(2t−2)+F_(t−2)²=F_t². Its ordinary Fibonacci value is odd. Thus h=F_t²+c works for all such t. If c+D⊂Q, choose any index s≥2 with F_s odd. Then h=F_s+c works with ordinary index s for every entry, taking a squared index giving c+d. Both yield infinitely many h.

For the positive-density assertion, in the first case use the single sequence of prime translates p+F_t²+c on the selected residue class of t, and in the second use p+F_s+c on a fixed odd-Fibonacci index class of s. The [supported-ray second moment](../density/RATIONAL-RAYS-AND-PROGRESSION-DENSITY.md) applies directly. One may add the constant ordinary term F₂ in the first construction or the squared term F₂² in the second to match its statement and then translate the bases by c−1. The parity-preserving step in that proof allows the chosen index class. Each resulting base shares the same prime across all D.

For multiplicity and predecessors, take growing admissible tuples of offsets F_t²+c or F_s+c and use Maynard’s Theorem 3.1 with the consecutive-prime isolation in (6.13). For the squares the ordinary-row square-image argument applies directly. For the linear Fibonacci terms take s=J+Ti with F_J odd, T divisible by 60; at every odd prime ℓ≠5 there are fewer than ℓ values modulo ℓ by the [thinned periodic-orbit argument](POLYNOMIAL-INDEX-PRIME-CLUSTERS.md), and at 5 there is only one. Choose the parity lift for the base so each candidate prime is odd. All offsets grow at most as exp(Ck) for k candidates. With k a sufficiently small multiple of log log X the [fixed-slope consecutive-prime proof](GROWING-PRIME-CLUSTERS.md) gives at least X exp(−C_D(log log X)^5) bases, at least c_D log log log X primes below each, and a following prime-free interval whose length tends to infinity. It eventually exceeds B. Every n+d therefore has precisely the same largest primes, and the constructions above supply their eligible representations. This proves the stated stronger multiplicity conclusion.

For the reverse density and multiplicity implications, in the finite alternative there are at most |C| common primes at any base. Each h∈C contributes (1+o(1))X/log X bases by the prime number theorem. Distinct h,h′ have at most O_D(X/(log X)²) bases in common by the prime-pair upper-bound sieve at their fixed nonzero difference; if the difference is odd there is no pair of odd primes. The first two inclusion-exclusion bounds give the asserted asymptotic and the estimate for multiple common primes. Empty C makes the desired representation impossible for every base.

## Concrete exact patterns

* The first pair with only finitely many common deficits is {0,9}. The complete possibilities for h are 2,3,5,17,26,56.
* The smallest diameter of a triple which can never have a common prime is 17, attained by {0,10,17}. The smallest diameter of such a quadruple is 10, attained by {0,4,6,10}. Pairwise compatibility alone cannot decide the whole configuration.
* Of all 8,191 normalized patterns with diameter 1 through 13, precisely one seven-element pattern admits unbounded common-prime multiplicity. It is {0,1,2,3,5,8,13}. Exactly one eleven-element pattern is possible with finitely many deficits: {0,1,2,3,4,5,7,8,9,10,12}, with unique h=2. Larger normalized patterns of diameter at most 13 have no common prime at any base.
* For five consecutive positions the finite set is {2,3}, and for four consecutive positions the E inclusion holds with c=0. This recovers the direct [sharp consecutive-block result](COMMON-PRIMES-ON-CONSECUTIVE-INPUTS.md).

The [classifier](classify-common-prime-patterns.mjs) and [census](common-prime-pattern-census.json) use exact integers. The analytic consequences are mathematical deductions. The original assertion for every input remains open.
