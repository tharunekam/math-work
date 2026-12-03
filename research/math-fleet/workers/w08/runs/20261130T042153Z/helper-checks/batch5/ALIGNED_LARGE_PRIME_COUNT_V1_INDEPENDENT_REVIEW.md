# Independent review: at least 2L distinct large primes

**Pass for ordinary mathematics, exact source assembly, named guard and API review. Pinned compilation is still required.**

Frozen source SHA256: `4cc891470d46fbbde57098f6ca2dcc0f0a6852f4d47f82bcb384baa2191202d7`. Guard SHA256: `0f8743b0199eee613a983de242c61ad29e68749f090add9ed021a3d58e366e86`. The selected statement is `Research.Erdos396.AlignedLargePrimeCount.many_large_prime_divisors`.

For N>=L>=19, the displayed reduced-factorial alignment and full-window divisibility imply that the descending product has at least 2L distinct prime divisors greater than L. No semiprime assumption is imposed.

## Proof review

The checked reduced-factorial depth theorem and normalized-alignment theorem supply N+1=c*(r(c)+1) for each 1<=c<=L. Expanding and cancelling c gives the exact untruncated factorization N+1-c=c*r(c).

The checked obstruction supplies r(c) mod 3=2, which together with Nat.mod_le implies r(c)>=2. Consequently its prime-factor set is nonempty; the empty-factor-set and unit cases are explicitly excluded.

Every prime factor of r(c) exceeds L: a hypothetical factor at most L contradicts the checked roughness premise. Thus the subsequent pure-power obstruction receives the required strict prime bound.

If the prime-factor set has cardinality below two, nonemptiness makes it a singleton {p}. Membership gives r(c)!=0, and every prime divisor equals p. The standard unique-prime-divisor theorem then reconstructs r(c) as p raised to the prime-factor-list length.

The proof transports that equality into N+1-c=c*p^e with congrArg. It does not rewrite inside the self-referential exponent. The repaired prime-power exclusion then contradicts the explicit whole-window divisibility hypothesis, establishing at least two distinct factors for every c.

The index j in range L corresponds exactly to c=j+1 in 1..L. Different j give different c, so pairwise coprimality from the checked obstruction yields pairwise disjoint prime-factor sets F(j). No prime can be counted twice.

Finset.card_biUnion turns the union cardinality into the sum of individual cardinalities. Each summand is at least two, and range L has L elements; the resulting bound is exactly 2*L.

For each prime in that union, divisibility passes from r(j+1) to N-j and then to the descending product. The product is nonzero because L<=N and j<L. These facts establish membership in the whole-window prime-factor finset; roughness adds the filter p>L.

The final subset-cardinality comparison gives the requested count of distinct primes in the actual full window. It neither assumes semiprime normalized factors nor counts multiplicities.

Boundary cases c=1 and c=L, zero/singleton factor-cardinality alternatives, and positivity of every window term are all explicitly covered. The earlier invalid uniform squared-size shortcut is not used.

## Exact dependencies and verification boundary

All five assembly chunks were independently reconstructed byte for byte. Height and normalized alignment match the actual successful source files from runs 46364736230 and 46363480058. The first 5,514 bytes are the exact checked BoundaryCarry prefix, included once.

The count contains the exact v2 prime-power exclusion repair, not the rejected v1 proof block. I independently rechecked the single replacement against the actual failed input: direct positive division comparison replaces the failed opaque-quotient omega derivation. The repaired exclusion and this complete count still require actual pinned compilation.

The named guard preserves every premise and the exact filtered cardinality conclusion. The unchanged deployed adapter accepts the source and guard and generates exactly the two selected axiom reports. Copied public dependencies are not counted as new results.

## Primary API checks

- [Nat.eq_prime_pow_of_unique_prime_dvd](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Factors.html#Nat.eq_prime_pow_of_unique_prime_dvd): The first explicit premise excludes zero. The second identifies every prime divisor with p. The conclusion uses the prime-factor-list length as the exponent, exactly as in hpow.
- [Nat.nonempty_primeFactors; Nat.mem_primeFactors; Nat.Coprime.disjoint_primeFactors](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/PrimeFin.html): Nonemptiness follows from r>1; membership supplies primality, divisibility and nonzero; coprimality supplies disjoint finite prime-factor sets with no extra nonzero premise.
- [Finset.card_eq_one](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Finset/Card.html#Finset.card_eq_one): The cardinality-one equivalence produces a singleton equality, in the orientation used by the membership rewrites.
- [Finset.card_biUnion](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/BigOperators/Group/Finset/Basic.html#Finset.card_biUnion): The only proof premise is PairwiseDisjoint on the index finset coerced to a set; the conclusion has union cardinality on the left, so the source correctly uses symmetry.
- [Finset.mem_biUnion](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Finset/Union.html#Finset.mem_biUnion): Union membership yields an index, its range membership, and membership in that indexed factor set.

Current official documentation corroborates the interfaces; actual pinned compiler output remains decisive. No numerical search, new numerical record, common endpoint construction, or parent/catalog closure is claimed.
