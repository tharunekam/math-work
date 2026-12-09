# Prime-factor lists in the repeated-41 forest

Five stock Lean 4.33.1 modules passed strict compilation. They turn the natural unitary product balance into a multiplicity-preserving permutation between the ordinary primes and all occurrences at the two exceptional roots and ordinary children. The factorization interface uses reconstruction of every nonzero product, primality of each factor, uniqueness up to permutation, and primality of 2 and 41. Primality of 5 enters the square-free binary-root argument.

Duplicate-free ordinary support rules out two copies of 5 at the binary root. Since 41 dividing 2^a+1 implies that 25 divides it, the binary root has product exactly 2^a+1 for positive a. For every e, the repeated root has product (1+41^e)/2. Each successor row splits into its exact multiplicities of 2 and 41 and its ordinary factors. The permutation itself requires only the natural balance, ordinary primality and exclusion of 2 and 41 from the ordinary support.

| Component | Status |
| --- | --- |
| Repeated41RootArithmetic, Repeated41RowSplit, Repeated41RootShape | Strict compiler exit 0 |
| Repeated41FactorizationCover, Repeated41FactorizationRoots | Strict compiler exit 0 |
| Repeated41OrdinaryCover, Repeated41RootProducts, Repeated41RawRoot | Pending pinned Mathlib build |

The compiler receipt includes exact commands, printed axiom sets, source SHA-256 digests and object digests. The union of the printed axiom sets is `propext`, `Classical.choice` and `Quot.sound`. [Factorization receipt](../../../../verification/erdos1052/prime41-tail/forest-valuation-2333/factorization-receipt.json)

### Build order

Use Lean 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and the project's Mathlib lock. Compile the following groups in order, placing the output modules on the same Lean search path.

1. From `lemmas/`, compile `Repeated41ForestSplit`, `Repeated41RowSplit` and `Repeated41RootArithmetic`.
2. From `lemmas/`, compile `Repeated41RootShape` and `Repeated41FactorizationCover`.
3. Compile `lemmas/Repeated41FactorizationRoots.lean` and `pending-mathlib/Repeated41OrdinaryCover.lean`. The latter binds the interface directly to `Nat.Prime`, `Nat.primeFactorsList`, `Nat.prod_primeFactorsList`, `Nat.prime_of_mem_primeFactorsList` and `Nat.primeFactorsList_unique`.
4. Compile `pending-mathlib/Repeated41RootProducts.lean`, followed by `pending-mathlib/Repeated41RawRoot.lean`.

The concrete Mathlib binding and the downstream ten-prime lower-bound assembly await hosted verification. The registered H2 upper bound remains open.
