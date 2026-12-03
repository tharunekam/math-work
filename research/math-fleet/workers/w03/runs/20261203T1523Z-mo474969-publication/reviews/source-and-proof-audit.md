# MO474969: source, proof, and admission audit

Audited read-only on 2026-12-03, after the parent acquired w03 generation 7. No claim, remote mutation, browser action, shared-file edit, or Lean recompilation was performed.

## Decision

**The mathematical proof is complete, source-faithful, and bound to valid standalone Lean receipts. There is no missing mathematical lemma or definition to repair. The next project action is proposal admission, not proof submission.**

The remaining substantive uncertainty is whether the community will admit an elementary question whose complete solution is already disclosed. The format validator does not decide that question. Do not promise an upstream proof merge or treat the 48-hour vote window as the only remaining obstacle.

## Exact theorem and source fidelity

[Pablo Spiga's MathOverflow question](https://mathoverflow.net/questions/474969/inequality-involving-factorials), posted July 13, 2024, asks for all natural p,a,m with 2≤p≤m and a≤p−1:
\[
\prod_{b=1}^{m}
\left(\frac{(a+bp)!}{a!b!}\right)^{
\binom mb p^{-b}(1-p^{-1})^{m-b}}
\le
\left(\frac{(a+mp)!}{a!m!}\right)^{1/p}.
\]
The primary page was fetched directly in this audit. It shows the original question and three comments, with no posted answer. Its comment about m=1 is outside the question's stated domain.

The proposed Lean statement uses p,a₀,a₁:ℕ, hypotheses 2≤p, a₀≤p−1, p≤a₁, and Finset.Icc 1 a₁. All divisions cast operands to ℝ, the factorial-ratio exponents are real, and the remaining polynomial powers have natural exponents. There is **no primality assumption**, so composite p is covered. Natural subtraction a₁−b is legitimate on the interval. The helper's (1/p)^b is converted to the source's 1/p^b by div_pow and one_pow. Multiplication order a+pb versus a+bp is harmless.

No omitted b=0 term, endpoint restriction, hidden asymptotic hypothesis, or weakened inequality was found.

## Mathematical completeness

Write F(b)=(a+pb)!/(a!b!). In F(k+1)/F(k), the numerator factor at r=p−a is p(k+1); cancelling k+1 leaves p times p−1 positive affine factors increasing with k. Thus log F has nondecreasing discrete increments and log F(0)=0.

The endpoint chord m log F(b)≤b log F(m) follows by comparing initial and later increments. The proof then uses the exact binomial first moment Σb·w_b=m/p, nonnegative weights, positive factorial ratios, and monotonicity of logarithm to obtain the source inequality.

The Lean code follows this argument through factorial_step, ratio_succ, chord_of_mono_step, factorial_log_chord, binomial_first_moment, and weighted_product_le_endpoint_inv. The final theorem has exactly the type of OMA.S_mo_474969.main. There are no unsupported applications of Jensen in the wrong direction. The strict strengthening mentioned in the exposition is unnecessary for this target.

## Exact artifacts and receipts

All paths below are under:
`/workspace/scratch/5e79e4361529/investigation/w03-20261203/mo474969`.

| Artifact | Relative path | SHA-256 |
|---|---|---|
| Proposed statement, 979 bytes | submission/statements/mo-474969.lean | 1baf643fad4c12a6c016aa0b14e56e11940be43a61c59263a03467b180b827ac |
| Proof, 8,265 bytes | submission/proofs/mo-474969.lean | ba9fa537ce5e3b22962dbe714b6d5c6bfe72512a4bfdea3a09b3deba9f0465e8 |
| Exact guard, 8,399 bytes | integration/stage/GuardedProof.lean | 8f0d31800fc310f89ede69b1b8ead8c805e55a135e2f8a1f298e776747fd81cd |
| Kernel receipt | integration/KERNEL_RECEIPT.json | f5dcde1b62180bc26a9865b45fe9e6cd3858c605b641f29268f530124c8b5248 |
| Proposal JSON, 1,669 bytes | proposal/content/proposals/mo-474969.json | 924dd6484693ad0347e0d2f1e9a81eee4eae3d88c9254d75b3b599e9814cdac9 |

This audit recomputed all hashes above and the four recorded execution-log hashes: every value matched. The staged statement/proof equal the submission bytes. The guard is precisely the submitted proof plus the recorded root-qualified type and axiom checks.

The receipt is dated **2026-12-03T11:47:12.414058Z**. Lean **4.33.1**, compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. All recorded executions exited zero. The proof compile emitted no diagnostics; the guard reports only propext, Classical.choice, and Quot.sound.

The proposed statement skeleton intentionally contains one sorry. The proof uses its **type**, and the recorded solution dependency closure contains no sorryAx. This is not an outstanding proof gap. Independent receipt review at **11:48:45.098586Z** confirms the same facts. Unchanged bytes do not need another optional Lean run.

Immutable research packet: math-work commit **b446e9c5453a1cf3bdc9cd5bf3bf6fbc59b5cfb6**, path research/math-fleet/workers/w03/runs/20261203T1141Z-mo474969. The live w03 RESUME.md from run 20261203T1316Z-brave-publication was fetched and agrees with the local handoff. The exact statement was also read at that immutable commit.

## Canonical admission and publication boundary

The latest saved proposal preflight is **2026-12-03T13:29:15.217945Z**, canonical main **d5709df4bc50c15201ddf2692c2ad1e415608990**. It records all three paths absent:

- content/proposals/mo-474969.json
- statements/mo-474969.lean
- proofs/mo-474969.lean

The unchanged proposal validator passed on the one-file addition; the clean patch reapplied to the same tree. No official OMA proof verdict exists, and no catalog admission or statement merge was recorded. The live worker STATE, updated **13:44:10.780097Z**, still records this boundary. These are timestamped observations; the parent owns the fresh canonical/PR reconciliation before any write.

The last saved publication attempt, recorded **13:41:42.616698Z**, timed out creating the proposal blob. Follow-up exact blob/ref reads were 404 and the source-number PR search was empty. No tree/commit/ref/PR write followed that timeout. Intended branch:
`math-fleet/proposal/mo-474969-924dd6484693`.

Historical PROPOSAL_PUBLICATION_INTENT belongs to w03 generation 6 / target generation 2. It is not a current authorization for generation 7.

## Concrete remaining actions for the owner

1. Reconcile the intended proposal branch, all matching PRs, and the latest canonical files. Refresh the one-file proposal preflight only if current canonical inputs changed. Preserve the complete-solution disclosure in why_open and the prepared PR body.
2. If still eligible, publish only content/proposals/mo-474969.json through the established proposal route. Existing title: “Problem proposal: A binomially weighted product inequality for factorial ratios”.
3. Await actual independent proposal admission. The [live proposal rules](https://lefttosolve.com/propose), fetched in this audit, require three qualified current-head approvals, no qualified objection, at least 48 hours, and no maintainer hold. Reviewers assess genuine open status and research suitability; those decisions are not satisfied by our local review.
4. Only following admission, submit the exact statement through its own reviewed route. Only after its canonical merge, compare the admitted statement with these bytes, run the unchanged official lint/checker on the proof, and submit the clean proof batch.
5. Record each observed PR/verdict/merge separately. Do not create publisher-ready.json or label standalone kernel verification as an official accepted verdict.

There is no mathematical reason to edit the proof now. The live project rules may make this proposal unsuitable because a full elementary solution is already public; the current proposal is appropriately candid, and that uncertainty must remain explicit.

## Sources inspected

- Live original source: https://mathoverflow.net/questions/474969/inequality-involving-factorials
- Live admission rules: https://lefttosolve.com/propose
- Local immutable mathematics and review files listed above.
- Live math-work:research/math-fleet/w03 STATE.json and runs/20261203T1316Z-brave-publication/RESUME.md.
- The latest local resume packet: /workspace/scratch/5e79e4361529/investigation/w03-20261203/resume-brave-1316.

