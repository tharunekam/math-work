# Shallit Hankel target: independent submission-readiness review

**Review snapshot: 2 December 2026, 10:54 UTC. Verdict: the draft statement is faithful on paper, and the certificate interfaces have no identified logical or forbidden-code defect; a complete eligible solution is still missing. Registration, final-proof verification, canonical acceptance, and a prize award have not been established.**

This is a complementary, read-only audit of the local submission materials. I did not repeat the mathematical searches or auxiliary-result reviews, compile Lean, contact GitHub, contact the prize offerer, or modify the active owners' files. The machine-readable companion `static-audit.json` records exact source hashes, static checks, and evidence limits. The parent session owns durable preservation of this review.

## 1. Exact materials and observed state

The inspected site checkout is `b0075058b328cadfdc699f506b65c9a3d7021485`. The working copies of `tools/lint.py`, `check.sh`, `proposal_check.py`, `proposal_vote.py`, `oma.sh`, `verdict_one.sh`, `batch_pr.sh`, and `VERIFY.md` exactly match their local HEAD objects. No network fetch was used to read repository objects. These are inspected snapshot rules, not a fresh assertion about live canonical main.

| Artifact | SHA-256 | Finding |
| --- | --- | --- |
| `content/proposals/shallit-hankel-nonvanishing.json` | `f97b20bc706fac6a1d2bc752071eaa235c8949dd3b9138e50b1facf8e10c1f7a` | Fresh local proposal validation passed. |
| `statements/shallit-hankel-nonvanishing.lean` | `3fe5238a271e42f690bc46f587f12ad488f40c14bc685816b6e9cc7bef6ba39c` | Fresh local statement lint passed; exactly one intended `sorry`. |
| `research/shallit-bctcs2014-hankel/Definitions.lean` | `d426e4cd3cca392643e5054ad9dbc0884de3a2627068dd6bb71c4aafe5813617` | Current definitions and helper interfaces inspected; zero `sorry` and zero forbidden-pattern matches. No new compilation performed. |

All three canonical target paths—proposal, statement, and proof—are absent from the pinned checkout's HEAD tree. The proposal and statement are local drafts. The newer claim receipt reports a proposal branch still at its base, with **no confirmed proposal-file commit, public registration PR, public CONTROL ownership, or service assignment**. Those are receipt-backed observations, not a live remote recheck.

The receipt's **GitHub pause through 11:45 UTC** supersedes `SESSION.json`'s older 10:40 instruction. Only the assigned coordinator should reconcile remote outcomes and current ownership after that deadline, respecting any longer service restriction. Reconcile an uncertain prior write before retrying; do not interpret a created branch as registration or an exclusive claim.

## 2. Independent statement-fidelity audit

The JSON and Lean statement express the target supplied for this review and agree with the preserved source comparison to Shallit's slides 32/35 and Oberwolfach Problem 44. I did not conduct a new source/prize search.

| Source requirement | Lean realization | Assessment |
| --- | --- | --- |
| Fixed point beginning with `1` | `letter 0 = .one`; recursion through the quotient by two | Correct base and recursive word. |
| `1→12, 2→23, 3→14, 4→32` | The paired `evenLetter`/`oddLetter` images are exactly `12,23,14,32` | No relabeling or alternative substitution. |
| Specified numerical values | `letterValue : Letter → ℤ` sends the four constructors to `1,2,3,4` | Fixed integers, not arbitrary parameters. |
| Every nonnegative shift | `∀ k : ℕ` | Includes zero and all later shifts. |
| Every positive matrix order | `∀ n : ℕ, 0 < n → …` | No upper bound, period assumption, or support bound. |
| Entries `a[k+i+j]`, indices from zero | `Matrix (Fin n) (Fin n) ℤ`, entry `sequence (k + i.val + j.val)` | Correct size, offsets, and Hankel convention. |
| Nonsingularity | `(hankel k n).det ≠ 0` over `ℤ` | Exactly the integer determinant question. |

The identification with the infinite fixed point is structural, not just a matching prefix: for positive indices the recursion gives the two substitution-coordinate identities; at index zero the even identity also holds because the left image of `1` is `1`. Starting at `1`, induction on substitution depth determines the prefix of length `2^t`; equivalently, strong induction on the index gives uniqueness. Thus the recursive definition describes the required word at every position. The displayed prefix `1223231423141232` is consistent with this argument.

There is no circular definition of the sequence in terms of nonsingularity, no hidden condition that excludes difficult matrices, and no use of a degenerate order-zero counterexample. The proposal correctly distinguishes this specific sequence from the broader existence questions for three real numbers or four integers. A counterexample here would decide this sequence's question; it would not disprove the broader four-integer existence question.

## 3. Certificate-interface audit and the formalization gap

The dense interface has the right obligations: an integer vector `v : Fin n → ℤ`, `v ≠ 0`, and the exact equation `H(k,n).mulVec v = 0`. Over `ℤ`, nonzero determinant makes this linear map injective; consequently these obligations force determinant zero. The refutation lemma separately requires `0 < n` before applying the universal target. It does not assert a witness exists.

The sparse interface is also logically sufficient. Its columns lie in `Fin n` and are injectively indexed; this prevents an artificial cancellation from repeating one column. An explicit coefficient is nonzero, and the row relation is required for **every** `i : Fin n`, with the exact entry index `k+i+column`. Nonzero determinant would make all columns linearly independent, hence this selected family independent, contradicting that nontrivial relation. No unproved equivalence from a numerical search is assumed.

Using the official linter's comment parser and banned-pattern list, the current module has no `sorry`, custom axiom, `native_decide`, `unsafe`, `partial`, compiler-trust operation, custom elaborator, external execution, string literal, or hash command. `decide`, `omega`, and `interval_cases` are ordinary proof-producing tactics here. This is a static audit, not a replacement for the kernel's dependency audit.

**A final submission cannot simply cite these research lemmas.** The research module defines its own `ShallitHankel.Letter`; the statement defines the distinct inductive type `OMA.S_shallit_hankel_nonvanishing.Letter`. Their sequence and matrix definition blocks are textually identical after whitespace normalization, but the two declarations are not thereby the same Lean objects. The author must either port the needed helper proofs to the canonical imported definitions or prove an explicit bridge. The official import allowlist also excludes importing an arbitrary research module. Necessary helpers belong in the one eligible proof file, following the canonical statement import and optional Mathlib imports.

### Evidence that must be refreshed

`SESSION.json` and `SHA256SUMS` still identify the older definitions hash `a7dc9410a6792d1b64e5388e6b1d799efdb68e51a857dcc141404ab1b7136eaa`. The current file additionally contains aligned-block lemmas. The preserved `audit/lean-axioms.log` covers the even/odd recurrences and the two refutation interfaces, but does not name those new lemmas or bind itself to the new file hash. At this audit snapshot, the root `shallit-lean-audit.log` is empty; the root `statement-compile.log` names the separate Surányi statement. These observations do **not** show a failed compilation. They show that those files cannot be used as current-hash Shallit verification evidence. The owner should record the appropriate completed command, exact input hash, exit code, and full axiom report when new verification finishes.

## 4. Registering the target

The existing JSON passes the inspected validator, is 1,885 bytes, and is below the proposal vote's 400-line and 20 KB limits. Its ID, filename, author/year fields, three allowed subject fields, and references fit the schema. `proposer: "tharunekam"` must match the actual PR author's GitHub login; the local CLI check does not verify the eventual PR author.

The authorized publication route is a PR titled **`Problem proposal: <title>`**, adding **only** `content/proposals/shallit-hankel-nonvanishing.json`. The statement, research files, receipts, and this report do not belong in that proposal PR. The inspected vote defaults require:

1. A schema-valid, precise, genuinely open, nonduplicate problem with supported references.
2. Three qualifying reviewers' latest approvals of the **current head**, excluding the author. Updating the proposal can require renewed approvals.
3. No qualifying outstanding change request, at least 48 hours open, a nondraft PR, and no `proposal-hold` label.
4. Actual canonical merge and subsequent catalog deployment, verified separately from proposal creation.

Qualifying approvals normally require a user account at least 60 days old and canonical merges on two UTC dates, the first at least three days earlier; eligible maintainers and explicitly trusted reviewers are alternatives. Objections have a lighter contributor rule: one merged PR suffices for an otherwise eligible account. Local AI review does not supply any of these GitHub votes. Workflow environment settings may change the defaults and must be checked when live publication resumes.

The proposal schema allows no structured `prize` key. The draft's sourced text accurately preserves the published £50 offer; adding an unsupported cash field would fail validation. Catalog registration does not itself establish current sponsor terms, a cash entitlement, or a site-administered award. The statement's passing local lint is especially easy to overread: `lint.py` recognizes proposal JSON files present in the local directory. That is why this draft can lint before it has been accepted into canonical main.

## 5. Turning a complete result into an eligible Lean proof

Once the target is canonically registered, the eligible terminal file is:

```text
proofs/shallit-hankel-nonvanishing.lean
```

Its required first import is:

```lean
import OMAStatements.S_shallit_hankel_nonvanishing
```

It must contain exactly one terminal declaration in the appropriate form:

```lean
theorem OMA.solution :
    type_of% @OMA.S_shallit_hankel_nonvanishing.main := …
```

or

```lean
theorem OMA.disproof :
    ¬ (type_of% @OMA.S_shallit_hankel_nonvanishing.main) := …
```

These show required signatures, not candidate proofs. A direct top-level disproof is supported by the inspected linter; the separate switch that disables **reduction-step** disproofs does not prohibit this one.

For an exact counterexample, supply concrete nonnegative `k`, positive `n`, and either an exact determinant-zero proof or all dense/sparse witness obligations above using canonical definitions. A zero determinant or row relation **modulo a prime** does not establish an integer zero. External code can discover a certificate, but the final equalities and nontriviality must be proved in Lean. A compressed sparse certificate avoids constructing a huge dense matrix, but it still must establish every row equation, directly or through a fully proved structural argument.

For a positive answer, prove nonvanishing for arbitrary `k` and arbitrary positive `n`. The finite bounds, selected shifts, circulant family, bounded column-support results, and generic refutation implications do not supply that theorem. A computer-assisted uniform argument must formalize its coverage and certificate-checking soundness as well as the finite computation. No auxiliary result should be relabeled or registered as the cash-prize resolution.

The exact final bytes must pass the current unmodified official pipeline. In the inspected version this includes the filename/type/import gates; no forbidden constructs; the default 512 KiB proof limit; compilation against the catalog's pinned formal-conjectures checkout; the root-qualified target guard; and a terminal-theorem axiom audit allowing only `propext`, `Classical.choice`, and `Quot.sound`. Submission compilation has a 30-minute timeout, separate from the 20-minute dependency-build timeout. This target has no answer-placeholder exception. The statement's intentional `main := by sorry` may be used to obtain its **type**, never as a proof term. A checker verdict for a statement only establishes elaboration.

Record the proof hash, checker revision, source/toolchain pins, command, exit code, guard, axiom output, and independent review for the same bytes. The inspected catalog pins formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; the session records Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Refresh these against the live protocol before final verification. The owner must use the shared exclusive runtime lock for the official checker, which stages modules and changes the Lake configuration. This audit did not run that checker.

## 6. Submission ordering, review, and acceptance

There is a material documentation mismatch in this snapshot. README and parts of `join.ts` describe pre-merge human review of statements. The actual `tools/verdict_one.sh` explicitly merges accepted statements/open proofs and leaves source verification separate. Do not convert either wording into a claim of completed human review.

For an ordinary standalone proof PR, the prerequisite statement must already be on canonical main **when the PR is filed**. The current single-file pipeline rejects a prematurely filed proof for good; pushing a later prerequisite into that same PR does not cure its filing time. The reference client also supports a specifically documented **`[batch]` route** in which a statement and its proof can travel together and are checked in dependency order. Proof credit is then subject to a 48-hour statement-age hold and review flags; the current batch code also considers recently merged statements from other routes. A batch is not a shortcut around the community-proposal vote. Given the campaign's single-file operating protocol, the conservative route here is proposal acceptance, then statement acceptance, then the complete proof. Refresh the actual live rules before choosing either route.

An independent internal reviewer must inspect the final hash, source fidelity, full scope, and the decisive argument or exact witness. This report is independent review of the statement and interfaces only. It is not an independent review of a nonexistent full proof, a canonical human approval, or a qualified community vote.

After actual submission, preserve the PR URL/head, the official check result tied to those bytes, and canonical main merge/file evidence. A fork commit or fork merge does not establish canonical acceptance. Even canonical checker acceptance/merge may leave an open result labeled as awaiting source verification. The inspected public review process distinguishes source fidelity and prior-art/newness review; a community confirmation route requires independent qualifying confirmations, an objection period, and maintainer sign-off before a result is confirmed as a new solution. Neither the author nor the author's second pass can supply the required independent canonical review.

## 7. Cash-prize boundary and next concrete gates

The preserved source documents a **£50 offer** for Shallit's specific problem. It does not record an award, current adjudication instructions, or sponsor recognition of this work. The site README expressly says the site pays no money for solutions and third-party prizes are separate. A canonical proof merge is therefore useful evidence, not prize adjudication.

The remaining gates are: reconcile and publish the already-reviewed proposal through the ordinary vote; register the faithful Lean statement; obtain either one exact counterexample or a genuinely unrestricted proof; adapt and verify that result against canonical definitions; secure independent review of the exact final artifact and official checks; obtain canonical acceptance and source/newness review; and separately obtain any recognition or award from the prize offerer. A future sponsor-facing package should contain the original problem reference, a clear mathematical proof or witness, the exact formal statement and checked artifact, and review evidence. No sponsor contact was made or authorized by this audit.

### Evidence locators

All site paths above are relative to `/tmp/math-fresh-8d35-yhb1brft/site`. Status was read from `/tmp/math-fresh-8d35-yhb1brft/SESSION.json` and the newer `/tmp/claim-8d35/cash-claim-receipt.json`. Scope and ownership came from `/tmp/claim-8d35/research/math-fleet/docs/OPERATING_PROTOCOL.md` and `CURRENT_USER_SCOPE.md`. The preserved earlier source comparison is `research/shallit-bctcs2014-hankel/audit/review.md`. Registration rules are in `content/proposals/README.md`, `tools/proposal_check.py`, and `tools/proposal_vote.py`; proof gates in `tools/lint.py` and `tools/check.sh`; ordering/merge behavior in `tools/oma.sh`, `tools/verdict_one.sh`, and `tools/batch_pr.sh`; public review/money distinctions in `VERIFY.md`, `CONTRIBUTING.md`, and README. Exact hashes are in `static-audit.json`.
