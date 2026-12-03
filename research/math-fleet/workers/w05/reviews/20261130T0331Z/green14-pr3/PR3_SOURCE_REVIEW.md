# PR #3: independent source review of the Green14 gap-112 proof

Repository: `tharunekam/open-math-agents` only. Reviewer: `/root/fleet_w01_w05`.

**Source status: `source_review_pass`. Kernel status: `kernel_verdict_pending_at_review`.**

This records the completed bounded read-only review. It is bound to the exact bytes below and is not a later refresh of CI status. No Lean compilation, official check, finite-certificate replay, branch mutation, lease change, or comment was performed by this reviewer.

## Decision and scope

No material source or statement concern was found. PR #3 contains a substantive candidate proof of the registered leaf `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1`. It does not replace the target with a weaker proposition, prove a trivial identity, or merely revalidate the same proof file on the inspected base.

This is a source-review verdict. Kernel execution and the transitive axiom report remain separate requirements. No acceptance, mathematical novelty, exhaustive duplicate-search result, or proof of the whole W(3,15) target is claimed.

## Immutable evidence

| Item | Observed value |
| --- | --- |
| PR | https://github.com/tharunekam/open-math-agents/pull/3 |
| Observed state | Open, draft, unmerged |
| Head | `48f32666a56b9f7609f1d9351ed4eb038c5e70dc` |
| Fixed validation base | `1802130f1dd8e2b387fb77e9475d80218d2ddf04` |
| Changed files | One added proof file; 435 added lines, zero deletions |
| Proof Git blob | `0ea17abba4c4db2675dbf2caa16bd24662016ab4` |
| Proof bytes | 46,008 |
| Proof SHA256 | `0c881b18c478a89fb2b340fa9f36695ba3f57f49a533d0137222337e6f976599` |
| Target Git blob | `3c13ae02855a990d0a05c3d0dac4b8d1aaae58c6` |
| Target bytes | 2,290 |
| Target SHA256 | `78fc66ee67f18397d5fc2660dba274653280d0be12f40754b22521fb2645c97a` |

Proof path: `proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.lean`.

Target reduction path: `reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.lean`.

[Exact proof](https://github.com/tharunekam/open-math-agents/blob/48f32666a56b9f7609f1d9351ed4eb038c5e70dc/proofs/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.lean) · [Exact target at the fixed base](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.lean).

The proof SHA256 was computed independently from the retrieved bytes and matches the PR description. Exact local copies are `PR3Proof.lean` and `PR3Target.lean` beside this report.

## Exact statement correspondence

The imported proposition is `OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1`. For every coloring of `Fin 217`, it assumes red at 108 and 112, blue at 109 through 111, no red three-term arithmetic progression in the prefix, and no blue fifteen-term arithmetic progression in the prefix. It concludes that some positive `d : Fin 109` makes positions `217−2d` and `217−d` red, blocking a red extension at 217.

The candidate's `endpointCase` has exactly that imported type. Its final `OMA.solution` refers directly to `OMA.W315Gap112.endpointCase`. The file defines its search inside `OMA.W315Gap112`; it does not redeclare the target namespace or proposition. No statement weakening or contradictory additional premise was identified.

Four reduction sources were read at the fixed base:

| Reduction path | Git blob |
| --- | --- |
| `reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.lean` | `3c13ae02855a990d0a05c3d0dac4b8d1aaae58c6` |
| `reductions/Green14.W_3_15.R1.H1.R1.H2.R1.lean` | `b9169c32e794034c197ca9dca3be91a88f1ba81d` |
| `reductions/Green14.W_3_15.R1.H1.R1.lean` | `2c0a6376e4d2cce51693752cfa4972e207118cfc` |
| `reductions/Green14.W_3_15.R1.lean` | `0606a2112a68884673db272b1bc8ec28829c34e0` |

They split the red endpoint obligation by midpoint color, the next red position, and the cases 112–114. Their implication transfers are actual proofs. The candidate does not invoke an unresolved parent theorem to establish its leaf. Importing the broader conjecture file is not itself evidence that its unresolved conjectures occur in this proof's axiom dependencies; that question belongs to the actual transitive axiom audit.

## Search soundness and boundary argument

The implementation has a substantive proof structure:

1. `Compatible` states that every genuinely red point remains a candidate and that auxiliary masks refer to genuinely red points.
2. `avoid_correct`, `erase_compatible`, and `choose_compatible` prove preservation of the relevant invariants.
3. `rawAction` checks progression bounds and the actual remaining mask before issuing a conflict or a forced choice.
4. `check_sound` proves soundness of the recursive Boolean search by induction.
5. `finiteObstruction` attempts the concrete search evaluation using `check_sound 218 initial (by decide +kernel)`.
6. `endpointCase` extends the prefix by red at 217 and translates the resulting forbidden progression back into the exact conclusion.

The large decoder and shortest-progression calculations are search heuristics behind the checked action interface. Their correctness is not a trusted premise: `rawAction` rechecks the facts needed to conclude conflict or a forced point, while splitting is justified by exhaustive color cases. A malformed heuristic could prevent successful search; it does not bypass the soundness theorem.

The endpoint transfer accounts for both colors and the boundary. A forbidden progression entirely below 217 contradicts a prefix hypothesis. A new blue progression ending at 217 contradicts its assigned red color. A new red progression ending there gives the two required red predecessors and a positive difference below 109. The natural-subtraction and finite-index conversions are explicitly handled in the source.

No `sorry`, `admit`, new `axiom`, `unsafe`, `implemented_by`, or `native_decide` was found in the submitted file. There are three `decide +kernel` occurrences: the progression-mask support lemma, the concrete obstruction, and initial-mask compatibility. This source observation is not a compiled axiom verdict.

## Checker and original-statement guard

At the fixed base, the inspected checker-source blobs are:

- `tools/check.sh`: `0863c4994bab16c572c45e96c10ce850144e9a47`.
- `tools/lint.py`: `914bb07844255fbc60d56444be5cb9542ddf0823`.

The ordinary step path generates the following effective root-qualified guard:

```lean
example :
    _root_.OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1 :=
  _root_.OMA.solution
```

It then appends `#print axioms OMA.solution`. The step branch of the linter does not set an axiom-skipping exception. The PR changes only the proof file, so it does not modify these checking tools.

This review establishes the intended guard mechanism from source. It does not establish that the guard or the axiom audit completed on this head.

## Freshness and prior work

The proof file is added relative to the fixed validation base. Reading the same path on the fork's `main` at review time returned 404. The candidate credits adaptation of bitmask invariants from a prior midpoint checker, while adding the gap-112 obstruction and its endpoint transfer. The cited prior midpoint blob itself was not independently verified in this bounded review.

These observations support classification as a fresh candidate for this leaf relative to the inspected fork snapshots. They do not establish exhaustive originality or freedom from all duplicate attempts elsewhere.

## Remaining gate and requested disposition

The material execution uncertainty is the large `decide +kernel` computation for `finiteObstruction`. The source disables its heartbeat limit and raises recursion depth to 30,000. The PR description expressly says that kernel runtime and the official verdict are pending. The description's earlier static-check success and independent finite-trace replay were not rerun by this reviewer.

The verifier owner should consume the actual exact-head kernel and axiom result, preserving this review as source evidence only. The PR description requests that this fixed-base fork-validation draft stay unmerged. Nothing in this review authorizes a merge or implies upstream acceptance.

No GitHub writes, branch or lease changes, comments, check reruns, external repository reads, submissions, or acceptances occurred in this audit. The structured companion is `PR3_SOURCE_REVIEW.json`.
