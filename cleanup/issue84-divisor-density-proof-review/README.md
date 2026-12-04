# Complete A071324 median proof and divisor-density research

**The complete A071324 median theorem passed Lean 4.33.1 in [run 47268400476](https://github.com/tharunekam/math-work/actions/runs/47268400476).** All 20 source modules and the final audit compiled successfully. A second agent verified the exact artifact and reproduced its receipt byte for byte. The public integration claim is [issue 84](https://github.com/tharunekam/math-work/issues/84); the research delivery is [PR 85](https://github.com/tharunekam/math-work/pull/85).

## Exact theorem

For a positive integer n, let χ(n) be the alternating sum of its positive divisors in decreasing order, starting with +n. There exists a real c such that

```text
lim N→∞  #{n ∈ {1,…,N} : χ(n)/n > c} / N = 1/2.
```

The theorem uses every positive integer, a strict inequality, and ordinary natural density. The final Lean declaration is:

```lean
theorem A071324.median : A071324.MedianConjecture
```

It has no additional hypotheses. The original 1,048-byte statement is frozen as SHA-256 `ff3bd03c574cdebd29d672194cf938ddbfe02a645af61c44eb1f7aa4eb69b0ff`. An independently generated audit also checks `example : A071324.MedianConjecture := A071324.median`.

This answers the existence question posed by Shreyansh Jaiswal in [OEIS A071324](https://oeis.org/A071324) on April 16, 2025. It does not determine a numerical value for c or prove uniqueness. The empirical value near 0.726 is not certified here. Targeted primary-source searches found no earlier solution to this exact question; exhaustive novelty and external acceptance have not been established.

## Proof structure

`FINITE_MEDIAN_PROOF.md` gives a complete finite-residue argument. Divisor reciprocals truncated at Y give a periodic approximation to χ(n)/n with error at most 1/Y. An elementary average bound on the logarithm of the Y-smooth part controls exceptional integers. Exact Chinese remainder counts give uniformly positive proportions for two prime-divisibility conditions. On each finite smooth-part class, at least one condition separates the normalized alternating sum from a prescribed threshold.

Consequently, arbitrarily narrow bands around a threshold cannot retain positive density. Periodic approximation then gives a continuous limiting tail distribution. The intermediate value theorem supplies the threshold of density 1/2. The 20 Lean files establish this chain through the concrete arithmetic hypotheses, ending in the full theorem.

## Actual compiler evidence

| Item | Exact value |
| --- | --- |
| Compiled source commit | `206bad68662383e4f56630f831b2a5201df56e7e` |
| Source tree | `e745fa067f95046d7105d7b7433ae9b2b8da47b5` |
| GitHub run / job | `47268400476` / `144824666424` |
| Lean | `4.33.1`, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Artifact | `15809299109`, 58,292 bytes, 96 members |
| Artifact SHA-256 | `4dc8fc9775dcb92f45de8213f3db2c114a2cf42184d7f33173e929a4d73db72d` |
| Full theorem's transitive axioms | `propext`, `Classical.choice`, `Quot.sound` |

The [verification directory](verification/run-47268400476) preserves the original ZIP, all 96 original members, decoded job log, source-to-Git binding, manifest and independent review. All 20 module exits, the isolated runner and the audit exited zero. The audit covers 41 declarations. The 19 compiler warnings concern unused arguments, redundant tactics, style and deprecated spellings; none admits a theorem. Source hashes, exact audit locations and the final proposition were checked independently.

Compilation ran offline with read-only sources and dependencies. The receipt records `full_target_proved: true`, `official_checker_run: false`, `canonical_acceptance: false` and `statement_registered: false`. This is an actual Lean kernel result for the full mathematical target. The project's separate official publication process remains pending.

Earlier runs 47265033065, 47265830911, 47267066879 and 47267870516 failed with genuine compiler diagnostics; the fixes were checked in subsequent runs. Historical preflight reviews are retained under `verification/preflight`. They are checker/source reviews, not additional compiler executions. `FORMALIZATION.md` is the original implementation assessment, superseded for current status by this README and the actual successful evidence.

## Verified single-file distribution

[standalone/A071324Median.lean](standalone/A071324Median.lean) contains the complete proof in 94,700 bytes with only `import Mathlib`. Its SHA-256 is `02050124bc45d1a06b94464568abe96facb2320647d27cfb0a2cd306511644b2`. The deterministic generator preserves every checked proof body and the original statement prefix.

The separate [standalone run 47270149793](https://github.com/tharunekam/math-work/actions/runs/47270149793) compiled that exact file and passed the full 41-declaration axiom audit. [Its evidence and independent review](verification/run-47270149793) verify the original ZIP, all 22 members, exact reconstruction and a byte-identical receipt replay. Official catalogue status remains separate.

## Companion density result

`PAPER.md` also gives a complete handwritten proof that the integers satisfying n − χ(n) > φ(n) have a natural density δ ≥ 1/210. That second assertion has internal mathematical review, but no complete Lean verification in this packet.

The multiples-of-210 inclusion is a prior observation of Ivan N. Ianakiev recorded in [OEIS A382837](https://oeis.org/A382837) on April 13, 2025. It is credited explicitly. The approximate numerical density 0.08 is not certified. `REVIEW.json` binds the manuscript and finite appendix to the reviewed bytes.

## Publication and coordination

The existing Left to Solve A382837 entry concerns the distinct even-gap conjecture, already solved in [canonical PR 20036](https://github.com/lefttosolve2/open-math-agents/pull/20036). This work does not replace that theorem. The A071324 brief returned HTTP 404, and bounded searches found no matching median proposal or canonical proof; a catalogue API search was unavailable, so this is not a comprehensive absence claim.

[PUBLICATION.md](PUBLICATION.md) records the documented proposal → reviewed statement → proof prerequisites and the unresolved catalogue classification. Any proposal must disclose this already public, kernel-verified proof. No external statement approval, canonical solution, prize or exhaustive novelty decision is asserted.

The scoped OPS task remains `cleanup:issue84-divisor-density-proof-review`, run `divisor-density-review-c9e7-20261204`, generation 1. Fresh control records govern ownership. Other sessions' proofs, claims and publication routes are preserved.
