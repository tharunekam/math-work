# The ordinary prime alternatives in the repeated-41 branch

The pinned Lean kernel verifies `Alternative41Disjunction.exclusive_alternative`. It proves that the finite ordinary support contains exactly one of 26407 and 53791. The support assumptions are written explicitly in the theorem. The bound on the binary exponent in the registered H2 remains open.

Let `u,v ≥ 2^64`, and take the fixed list `[3,5,7,13,127,163,1303,3301,3361,8191]`. The theorem takes a duplicate-free list V of primes greater than 18128 and requires the following.

- For all p in V, none of 3, 5, 7 or 13 divides p+1.
- Each q in V divides at most one p+1 with p in V.
- If no member of V divides p+1, then p+1 is 2^b times 41^c times a subset product of 1303, 3301, 3361 and 8191, with b positive and c nonnegative.
- The unitary Euler balance holds exactly for u,v, the fixed primes and V as stated in the source.

Including both primes makes the fixed Euler product greater than two even at the limiting special factors. If both are absent, the three-rate forest estimate bounds the residual reciprocal mass by 55 per million. The exact Euler balance requires more than 55.158540 per million. The proof permits all trees of arbitrary finite size. The finite seed sieve contains 2000 cells. The complement is bounded uniformly over both unbounded exponents. Its separate Python certificate gives the sharper total 54.371873 per million. Unresolved sieve cells are counted in the upper bound and require no primality oracle.

The independent kernel command, exact input and object hashes, transcript of the axiom audit and Python verification are in `interval-kernel-receipt.json`. The standard-library-only `interval-alternative.py` reproduces the witness table and exact rational inequalities in `interval-alternative.json`.

The exploratory interval search in `interval_search.py` is separate from the theorem. At cutoff 100000000 its over-approximation visited 1967 search states and left 261 open. These are unresolved support patterns. They do not constitute instances of a unitary-perfect number. The search increases the cutoff without proving an upper bound on the number or size of its prime factors.
