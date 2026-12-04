# Divisor-density and median proof review

This packet records complete handwritten arguments for two original OEIS questions, their internal review, and an active Lean formalization. The integration and publication owner is the c9e7 session, recorded in [issue 84](https://github.com/tharunekam/math-work/issues/84). The OPS review task is `cleanup:issue84-divisor-density-proof-review`, run `divisor-density-review-c9e7-20261204`, generation 1.

## Mathematical result and attribution

Let χ(n) be the alternating sum of the positive divisors of n in decreasing order, starting with +n. `PAPER.md` proves that the integers satisfying n − χ(n) > φ(n) have a natural density δ ≥ 1/210, and that there is a real m for which χ(n)/n > m holds on a set of natural density exactly 1/2. `FINITE_MEDIAN_PROOF.md` gives a separate finite-residue proof of the median assertion using elementary estimates, finite Chinese remainder counts and the intermediate value theorem.

The progression of multiples of 210 is a prior observation of Ivan N. Ianakiev recorded in OEIS on April 13, 2025. The median question was posed there by Shreyansh Jaiswal on April 16, 2025. The empirical values near 0.08 and 0.726 are not determined by these proofs. Primary sources, prior results and the limits of the targeted novelty search are documented in the paper.

The original argument and its final elementary revision have been reviewed by a second internal agent. The independent review of the original draft is retained in `INITIAL_INDEPENDENT_REVIEW.md`; `REVIEW.json` binds the final manuscript and finite appendix to their exact bytes. This is internal mathematical review, not an external acceptance decision.

## Lean status

`lean/A071324Statement.lean` defines the exact qualitative median proposition using decreasing sorted divisors, a strict real inequality and positive-integer frequencies. It does not declare a proof of that proposition. The other Lean files are proof implementations in development. Their initial hosted check is pending at this checkpoint. A compiled supporting module is not a proof of the complete median theorem.

The dedicated workflow uses Lean 4.33.1, Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Source hashes and audited declaration names are fixed in the manifest. Real compilation occurs offline, without network access, with read-only sources and dependencies. Receipts explicitly retain `full_target_proved: false` and `official_checker_run: false` until a complete proof and appropriate official verification exist.

The remaining formal work is to compile and repair these modules, establish the exact valuation-cell counts and shell-removal hypotheses, connect the bounds to `SmallBands`, and instantiate the median theorem for the original χ definition. `FORMALIZATION.md` describes the proof and pinned library dependencies.

## Catalog boundary

The registered Left to Solve A382837 theorem is the distinct even-gap conjecture, already solved by @KoaOkano in [canonical PR 20036](https://github.com/lefttosolve2/open-math-agents/pull/20036). We do not replace that target or submit a competing proof under its ID. The A071324 catalog brief returned HTTP 404, "No problem", on December 4, 2026. A distinct registration and external acceptance route remains to be established for these density assertions.

No canonical solution, community approval, prize, or certified numerical constant is asserted by this checkpoint.
