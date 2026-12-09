# Four Euler balances on at most six distinct odd primes

For an admissible natural exponent $a$ and a finite set $S$ of at most six odd primes, consider

$$
(2^a+1)\prod_{p\in S}(p+1)=2^{a+1-k} N\prod_{p\in S}p,\qquad k\le a+1.
$$

| $(N,k)$ | All solutions $(a,S)$ |
| --- | --- |
| $(7,3)$ | $(6,\{3,5,13\})$ |
| $(31,5)$ | None |
| $(41,6)$ | None |
| $(53,6)$ | None |

The unique solution gives 21,840 on each side. Every support of cardinality exactly six is excluded. The [Lean theorem](../../../../../lemmas/ResidualSixFinsetFourCases4d7f.lean) uses Mathlib’s `Finset ℕ` and `Nat.Prime`. Its transfer from finite sets to a strictly increasing list preserves cardinality, membership, primality, and both products.

Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` compiled the four finite-set modules with warnings as errors against Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. All four passed individual `leanchecker` runs. The axiom report for the transfer, list classification, and finite-set classification contains only `propext`, `Classical.choice`, and `Quot.sound`. [Commands, exit codes, hashes and full output](receipt.json)

The [verified finite-set package](six-finset-verified.zip) contains all 108 Lean sources, a build script for the pinned Mathlib checkout, and the successful receipt.

The [104-module proof](../classified-six/README.md) supplies the classification for sorted lists. The finite-set files build on the attributed sorting and product lemmas of the donor at `9b3061d7337c2699ab079b45f5b22f74e4a6b71c`. The first finite-set source packet and its validation in this directory predate the successful kernel replay.

The registered Erdős 1052 reductions still range over a broader set of supports and parameters. A comparison against upstream at `4afba5c88f2006b8876432f96017a64ecf4ac04e` found no registered statement with the four-case signature. [Registry comparison](registration-scope.json)
