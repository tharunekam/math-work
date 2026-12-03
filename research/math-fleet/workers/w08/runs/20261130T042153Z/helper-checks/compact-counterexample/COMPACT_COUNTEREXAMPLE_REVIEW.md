# Independent review: compact three-term counterexample

**Verdict: PASS for exact source semantics and independently recomputed integer arithmetic.** This is not a Lean compilation or axiom-audit result. The author’s source and guard files were not modified.

## Frozen artifacts

| File | Bytes | SHA256 |
| --- | ---: | --- |
| CompactCounterexample.lean | 2450 | `2c186f69c26575a25fdc1826b7b21ac087ce285c7ae58634a0e7987f82928dd9` |
| CompactCounterexample.guard.lean | 808 | `cf21f94fdb44eee6ce2c31107acb1d46a25751b14d288c1b3dce42ff8f8f83e9` |

The four guard statements match the four source propositions exactly after whitespace normalization. They are unconditional statements at n = 9,541,773,125; no variables, extra hypotheses, or changed endpoints are introduced. Every guard names the original theorem through its fully qualified root namespace. The guard is intentionally an import-free fragment to be checked after the source, not a standalone module.

## Mathematical argument

At n = 9,541,773,125, the base-17 digits from high to low are 1, 6, 4, 5, 4, 0, 0, 0, 1. Each digit is at most 8, so doubling causes no carry. The actual Lean proof uses Mathlib’s finite Kummer filter instead of this informal digit observation. Its cutoff is valid because 2n = 19,083,546,250 is strictly below 17^10 = 2,015,993,900,449. Therefore every possible carry position is covered by indices 1 through 9.

| Index | 17^index | n modulo 17^index | Twice the remainder | Carry predicate |
| ---: | ---: | ---: | ---: | --- |
| 1 | 17 | 1 | 2 | false |
| 2 | 289 | 1 | 2 | false |
| 3 | 4,913 | 1 | 2 | false |
| 4 | 83,521 | 1 | 2 | false |
| 5 | 1,419,857 | 334,085 | 668,170 | false |
| 6 | 24,137,569 | 7,433,370 | 14,866,740 | false |
| 7 | 410,338,673 | 103,983,646 | 207,967,292 | false |
| 8 | 6,975,757,441 | 2,566,015,684 | 5,132,031,368 | false |
| 9 | 118,587,876,497 | 9,541,773,125 | 19,083,546,250 | false |

All nine predicates are false. Independently, the Legendre sum for (2n)! minus twice the sum for n! gives valuation zero at 17. This independent computation uses repeated integer division and does not expand the binomial coefficient.

The exact identity n−1 = 17^4 × 114,244 establishes the second theorem. The offset-one factor is in the product over range 3 defining n.descFactorial 3, so divisibility passes to the complete window. Its valuation at 17 is exactly four: the neighboring factors n and n−2 are both nonmultiples of 17. Assuming the full window divides the central binomial coefficient would imply that 17^4 divides it. The prime-power factorization criterion then gives 4 ≤ 0, a contradiction.

## Source and API review

The cutoff and carry-set signature were checked against the [official Kummer API](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Choose/Factorization.html#Nat.factorization_choose'). The proof substitutes equal summands n and n, and its filtered predicate and half-open index interval match the declaration. The [logarithm API](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Log.html#Nat.log_lt_of_lt_pow) requires a nonzero argument and a strict power bound, both discharged by closed arithmetic.

The [descending-factorial product identity](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Factorial/BigOperators.html#Nat.descFactorial_eq_prod_range) includes the index-one factor because 1 < 3. The [prime-power factorization criterion](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Factorization/Basic.html#Nat.Prime.pow_dvd_iff_le_factorization) is applied from divisibility to an exponent inequality, with the required nonzero proof supplied by the [central-binomial API](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Choose/Central.html). The same-repository Git object 31845ce9df14ea89b6b1d3c8f93ad4651456651a independently corroborates the two product/divisibility call patterns; this review makes no assertion that its historical path remains on current main.

The source imports Mathlib alone. Its four declarations contain no open-conjecture theorem references, axioms, admitted terms, unsafe declarations, native_decide, or hidden ambient assumptions. The finite `decide` expression evaluates nine tests on explicit natural numbers. The current public documentation confirms API shapes; only the actual pinned compiler can settle elaboration compatibility and the complete axiom dependency report.

## Scope and remaining gate

This proves the stated nondivisibility core at one explicit endpoint, conditional only on successful compilation of the exact bytes. It does not prove or refute the existential Erdős396 conjecture and does not claim formal proofs of the additional selected-prime-payment or prime-power-size properties in the numerical research packet.

The remaining gate is exact-byte compilation together with the named guards and an axiom report in the intended Lean/Mathlib environment. No source fix was identified by this independent review. Reproduce the arithmetic and exact-byte checks with `python3 compact_counterexample_independent_review.py` in this directory.
