# Independent review of the ordinary R47.H3 forest consequences

**PASS, with the stated partial scope.** I independently reviewed the frozen report against the literal registered parent and existing H2, without contributing to its derivation. No mathematical correction is required.

The reviewed report has SHA256 `f7921962890f98dfecfe2d107330e5832f278165ba8b7e9aa51032d3cce3d5d7`. Its source bindings, author checker and recorded witness match the manifest. The registered parent remains Git blob `39c3b79102e2499a996e5e54c6b69e6782e95088`.

## Successful orbit and forest

The first-arrival reasoning respects natural-number subtraction. A failed pivot guard makes the full state stationary; arrival at D is absorbing. The two H3 observations therefore force at least four active steps before arrival, each with a distinct external odd prime in decreasing order. Exact division at these steps gives the stated balance identity.

Taking an external prime valuation gives a nonnegative integer sum equal to zero or one. This establishes the full squarefree, unique-parent, noncollision accounting and the initial-prime roots. Edges decrease prime labels, so the graph is a forest. Internal valuations give the exact 2-adic budget and the product of the odd labels; neither conclusion is being inferred from H2's weaker cardinality bound alone.

## Fixed-length finiteness and the 4c bound

For each fixed core c and node count k, the decreasing-order edge patterns and odd labels have finitely many possibilities. The recursive node values are positive for every positive t-vector, including vectors not arising from prime nodes. Their product of ratios p/(p+1) is strictly increasing under a proper coordinatewise increase, because at least the changed node increases and every other factor is nondecreasing. The required balance value strictly decreases with the sum of t. The valid vectors thus form an antichain. The supplied induction proves the needed Dickson property, and the finite union over types and k<=K yields finitely many exponents.

This is finiteness for fixed K, not a bound on K itself. The report correctly supplies neither a numerical A(c,K) nor a uniform H3 bound.

The seed-prime residue calculation is also sound. Even a makes -1 a square modulo r and gives v2(r+1)=1. Odd a makes -2 a square and gives r=1 or 3 modulo 8, hence v2(r+1)<=2. A seed prime r>4c is external; if its tree were a leaf, its exact label equation would imply r+1<=4c. Its nontrivial tree is therefore forced, but no bound on that tree or root follows.

## Qualified odd-exponent restriction

The core condition that every q|c is 1 modulo 3 ensures 3 divides neither c nor C. For odd a, the initial external prime 3 must occur exactly once and cannot be introduced by any successor. This gives 3 not dividing a; all other pivots are 1 modulo 3 and have odd 2-adic labels. The external seed part is consequently 3 modulo 8.

For a>=3 the seed itself is 1 modulo 8, so its internal part must be 3 modulo 8. The only core primes able to divide that seed are 1 or 19 modulo 24. Exactly an odd sum of the seed valuations at the latter primes gives the required residue. The report correctly retains this core/seed intersection case. The complete exclusion of odd a requires the additional absence of 19 modulo 24 core primes; it does not follow from the modulo-3 condition alone. The c=1 corollary and the stated odd-exponent domain are valid.

## Evidence and remaining gap

A separate small check binds all seven manifest inputs/evidence files and verifies only the predetermined c=1,a=6 replay. It obtains the states 65,70,80,96,128, the pivots 13,7,5,3, disjoint edges 13 to 7 and 5 to 3, budget seven, and normalized product 65/128. This witnesses the hypotheses and forces B>=5 for that core. The author checker was read, not rerun or modified. Universal conclusions depend on the ordinary proofs above, not this finite witness.

**H3 remains unproved.** Unbounded pivot counts and two unbounded seed-root trees remain possible under these arguments. No target was acquired, no Lean proof was written or checked, and no remote state was changed. The parent/H2 input files preserve historical snapshots and prior authorship; their old operational status text is not a fresh status assertion by this review.
