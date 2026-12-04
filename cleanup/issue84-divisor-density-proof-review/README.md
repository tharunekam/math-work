# Two Lean proofs on alternating divisor sums

**Two source questions have complete, unconditional Lean proofs.** For A071324, some strict upper level set of the normalized alternating divisor sum has natural density exactly one half. For A382837, the integers satisfying the alternating-divisor and totient inequality have strictly positive natural density. Both proofs passed Lean 4.33.1 as modular developments and as standalone files. All four research PRs merged into `tharunekam/math-work`. The separate upstream registration and acceptance process remains pending. [A071324 source](https://oeis.org/A071324) · [A382837 source](https://oeis.org/A382837/internal) · [Publication status](PUBLICATION.md)

| Source question | Merged modular proof | Merged standalone proof |
|---|---|---|
| A071324 median | `e8986d23bbe99848c639b1ad8b0d05a3f550700c` · [PR 85](https://github.com/tharunekam/math-work/pull/85) | `6f3dc6f82a32da73baa4b91c13c838d64cd73002` · [PR 90](https://github.com/tharunekam/math-work/pull/90) |
| A382837 positive natural density | `c9334874d956662757ae2501ca9ce6a6ec620234` · [PR 93](https://github.com/tharunekam/math-work/pull/93) | `257d72d88cffb0284fb79d722fcf86bd7e2c0e8d` · [PR 103](https://github.com/tharunekam/math-work/pull/103) |

## A071324 median theorem

For a positive integer n, let χ(n) be the alternating sum of its positive divisors in decreasing order, starting with +n. There exists a real c such that

```text
lim N→∞  #{n ∈ {1,…,N} : χ(n)/n > c} / N = 1/2.
```

The theorem uses every positive integer, a strict inequality, and ordinary natural density. Its complete Lean type is

```lean
A071324.median : A071324.MedianConjecture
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

## A382837 positive density theorem

The same alternating divisor sum $\chi(n)$ defines the inequality $n-\chi(n)>\varphi(n)$. The Lean declaration `A382837Density.positive_density_exists` proves that a strictly positive real number is the limit of the fraction of positive integers through $N$ satisfying this inequality. The formal lower bound is $1/40320$, obtained from multiples of $8!$. Ivan N. Ianakiev recorded the stronger progression of multiples of $210$ on April 13, 2025, which gives a lower bound of $1/210$ once convergence is known. The numerical estimate near $0.08$ remains empirical. [Original question and attribution](https://oeis.org/A382837/internal) · [Density proof and exact theorem](density/README.md)

The modular compiler run checked 36 source modules and audited 147 declarations. A second run compiled the 168,375-byte standalone proof and audited the same declarations. The final theorem has only `propext`, `Classical.choice` and `Quot.sound` as transitive axioms. [Modular verification](verification/run-47277324819/) · [Standalone verification](verification/run-47279576129/) · [Single-file proof](density/standalone-checker/A382837DensityProof.lean)

## Canonical publication

Each source question has a proposal-only branch on the contributor fork. The official format and snapshot-duplicate validator passed for each proposal. The latest exact-head checks found no upstream PR for either branch. Both proposals disclose the public proofs and request catalogue classification. The existing catalogue root `oeis-a382837` credits @KoaOkano’s proof of the separate even-gap conjecture. [Publication status, branch heads and next steps](PUBLICATION.md) · [Existing even-gap proof](https://github.com/lefttosolve2/open-math-agents/pull/20036)
