# Independent review: Erdos32 logarithmic-bound child

## Verdict and scope

**Source fidelity and the analytic bridge are reviewed. The full child candidate is not integrated or verified.** The coordinator stopped this target after observing a desk response `404 not_found_or_solved` with `No open step right now`, and the canonical checker independently rejects step-disproof submissions. No completed target, accepted upstream result, or prize solution is claimed.

The scoped target is `Erdos32.erdos_32.variants.log_bound.R1.H2`, with disproof polarity. Its exact required declaration would be:

```lean
theorem OMA.disproof :
    ¬ (OMA.R_Erdos32_erdos_32_variants_log_bound_R1.H2) := ...
```

The first import must be `OMAReductions.R_Erdos32_erdos_32_variants_log_bound_R1`. The target is not the original Erdős conjecture and is not a new disproof of the accepted logarithmic-bound parent.

## Post-claim deconfliction

The w22 claim is commit `43fdb5a814b0b8e2f8f582b6c50eb6141dfe8a2c`. The newly observed worker branches contain no own worker state or claim record and no target collision:

| Worker | Head | Observed lineage |
|---|---|---|
| w26 | `0a2599a844f79d53b7194f0b0cc35844bae648c6` | Main A087597 research checkpoint |
| w27 | `51afdbc137e913fded42a887db9ffd59755e53f3` | Main lineage plus unrelated arxiv-2602.07563 intake archive |
| w28 | `c9334874d956662757ae2501ca9ce6a6ec620234` | Earlier main base without worker changes |

## Exact statement and mathematical bridge

H2 asserts existence of the same set A of natural numbers and natural C,N₀, with C≥1, eventual coverage of every n≥N₀ as p+a for prime p and a∈A, and the counting estimate on the exact finite interval Icc 1 N:

`card ((Finset.Icc 1 N).filter (fun a => a ∈ A)) ≤ C * Nat.log 2 N`.

The reviewed bridge preserves every quantifier and hypothesis. It maps eventual prime coverage directly with `Filter.eventually_atTop.mpr`. Casting the cardinality estimate to the reals and applying `Real.natLog_le_logb N 2` yields the bound `(C / Real.log 2) * Real.log N`. Multiplication is valid because the cast of natural C is nonnegative. Norms are removed using natural cardinality nonnegativity and `Real.log_natCast_nonneg`. The unconditional Mathlib lemma handles N=0 and N=1 as well; no positive-N premise is silently added. Ignoring the unnecessary premise C≥1 strengthens the bridge, without weakening the H2 statement.

The bridge does not assume canonical H1, invoke the upstream conjecture as a proof, or add any hypothesis. It would compose with the copied accepted parent disproof to prove ¬H2.

## Source fidelity and attribution

Base: `b454b84e83c4c4183c6059668dc21700a18ffe0e`.

- Prerequisite: `reductions/Erdos32.erdos_32.variants.log_bound.R1.lean`, blob `1056ac0997c7d2669df170e245a51d6c054172f4`; SHA256 `8d403cf7d1cc310dbcbe8f394db6d3d8e8180638f30be4c8e29521c75768648e`.
- Accepted parent: `proofs/Erdos32.erdos_32.variants.log_bound.lean`, blob `ce422f204f808b185463c07957b3afa82c79c9d1`; SHA256 `da90dc3a168e52e98aa7f93b58bca4b82f395fe36dc15442f13a372bcb2dfc7c`; 316,396 UTF-8 bytes.

The retrieved accepted parent bytes match the canonical blob exactly. Comparing `root-reuse.lean` to that source shows only two code changes: its first import becomes the canonical reduction import, and its final theorem is renamed from `OMA.disproof` to `OMA32RootDisproof`. Every mathematical proof body and original attribution comment is unchanged. The comments credit Artyom Radomskii, arXiv:2610.14127, and identify adapted Mertens estimates. The candidate adds only an honest placeholder comment stating integration is pending; it does not contain the completed child theorem.

This is provenance and byte-fidelity evidence, not a new independent line-by-line mathematical certification of all 5,750 lines of the accepted parent proof.

## Verification evidence and limits

The standalone `w22-bridge/Core.lean` analytic bridge passed `lake env lean ../w22-bridge/Core.lean` under Lean 4.33.1, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, with exit 0 and empty stdout/stderr. Its receipt SHA256 matches the inspected Core source. This checks the unfolded parent statement, not the final `type_of%` wrapper or child submission.

No full accepted-parent recompile, final child theorem check, or final child axiom audit was run. The canonical checker permits only `propext`, `Classical.choice`, and `Quot.sound`; no final axiom set is claimed here.

## Official submission gate

At the inspected canonical commit, `tools/step-disproofs-enabled` is absent. `tools/lint.py` rejects child disproofs with: `step disproof submissions are not enabled yet; file a false-step review report`. No checker, allowlist, flag, or registry was modified to bypass this requirement.

The sanctioned route is the repository's Review report form, using the finding `A reduction step (H1, H2, ...) is false` and linking exact Lean evidence for maintainer review. Its source is `.github/ISSUE_TEMPLATE/review-report.yml`; `tools/review_vote.py` explicitly routes disabled step disproofs to maintainers. A report must concern the pre-existing reduction, disclose the new evidence, preserve source credit, and must not be presented as independent community confirmation of our own evidence. An exact quoted issue search for the child ID returned no existing reports at review time.

## Disposition

Retain this as a reviewed, unsubmitted research checkpoint. The target is stopped as ineligible. Preserve the verified analytic bridge for reuse, and do not label the incomplete candidate READY_FOR_PUBLISH, accepted, merged, or a solved prize problem. File hashes, complete verification limitations, and the integrator blocker receipt are recorded in REVIEW.json.
