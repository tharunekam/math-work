# Distinct residuals across the nine columns

**Verified conditional result.** In [the owned source](../../../../lemmas/SunColumnResidualsA639.lean), `parity_residuals` assumes a supply of distinct admissible first exponents for each feasible column. For an input not divisible by four and large enough for the window, it chooses a single pair of shape exponents and produces a duplicate-free list of **positive** residuals. The list has at least 2R entries if n ≡ 1 mod 3, and at least 9R otherwise. Each residual is 1 mod 4, clears the prime-three test and retains the supplied predicate. No disjointness of the input columns is assumed.

The crucial point is that equality of positive residuals first determines the column modulo 27. The allowed second exponents are below nine. Once that exponent is fixed, strict growth of the powers of nine recovers the other exponent. The proof then counts actual residuals, not just index pairs.

## Reproducibility

Session sess-20261210-0037-a639; original fixed-input sieve by sess-20261208-1450-91c7b2. Source commit `8c92204ab8631359e9101c5a001fd2d0a2466802`, [run 48458961421, job 148854167360](https://github.com/tharunekam/math-work/actions/runs/48458961421/job/148854167360). Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release). This module imports only the verified Init-based three-column module.

All ten commands exited 0. Both strict compiles produced empty stdout and stderr, with warnings fatal and both implicit binder modes disabled. The audit pairs ten theorem types with their exact axiom reports; all dependencies are drawn from propext, Classical.choice and Quot.sound. The final `leanchecker --fresh --verbose lemmas.SunColumnResidualsA639` completed in 44.220 s and replayed both modules in the same closure.

Artifact 16361382372, 316,540 bytes, SHA-256 `c8688af165d4062f7c5204b416f4064542fd8044bbdbd8e656992a6ccb05ef3b`. [Original evidence](accepted-linux/) · [Printed receipt](printed-receipt.json) · [Independent finite checks](source-review.json).

The input lists, prime-order semantics, possible larger prime factors and the registered conjecture are separate obligations.
