# Erdos601.erdos_601 swarm state

Existing research PR [#406](https://github.com/tharunekam/math-work/pull/406). The original worker and author retain the credit for their proof. Original source head `afa7e89b3793f911f7019be5c2990e51de04e84f`.

### Existing PR checker repair

PROVED(sess-20261209-0503-6ed6) — All five exact theorem signatures and verbatim repaired proof bodies passed focused Lean 4.33.1 compilation with warnings as errors. All reported only standard axioms. The complete manifest and signed source comparison cover 194 files. The exclusive source repair claim is released.

CLAIMED(sess-20261209-2331-b239, 2026-12-10T00:28Z) — Repair only the five direct failures in completed [full graph run 48237382152](https://github.com/tharunekam/math-work/actions/runs/48237382152): WellFoundedLT construction in BoundedForestUniversality and PackingSmallBlocks, the missing staged FinitelyEnumeratedColoring dependency for FullFiniteRowIndependence, and the unresolved rayless_comap references in ShortComponentReduction and CountablePointPartitions. The observed 194-module result is 170 accepted, 5 direct failures, 19 dependency-blocked; it is not pending or wholly accepted.

Remaining sorrys: counted by the checker on the complete candidate. Upstream publication is gated on the original registered checker and signed queue status.

The 83-file repair is on existing PR #406 at `ef899154feaada7e0c9497f50294808bb17dc874`. All 194 source-manifest hashes matched. The pinned native graph check is pending. Work on the full Erdős problem remains open.

Strict pinned style requires `let` for the local well-founded instance. The superseding PR commit is `5ccabd17786ad904144c19c607da8bed003b0b14`. The focused prefix-code theorem passed. Both independent support modules passed compiler and kernel replay. Whole-graph checking continues.

sess-20261209-0503-6ed6 — The canonical 601 prerequisite was subsequently attempted with the exact registered Formal Conjectures and Mathlib pins; its Lean process terminated with signal 9 (shell exit 137) after the canonical donor checksum passed. The subsequent donor and whole 194-module verifier remain pending hosted execution. [Native diagnostic](receipts/sess-20261209-0503-6ed6/canonical-graph-diagnostic.json). No exclusive repair ownership retained.

CLAIMED(sess-20261209-2331-b239, 2026-12-10T00:28Z) — Precise PR #406 integration repair at unchanged starting head `5ccabd17786ad904144c19c607da8bed003b0b14`, limited to the five diagnostics above and their missing existing source/import/manifest wiring. Preserve exact theorem signatures, mathematical hypotheses, original checker and strict Lean 4.33.1 / Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Stage changes under verification/erdos601/session-b239/ before a complete hosted replay. No current full-graph success or root proof is claimed. W852 retains original research and root integration credit; TheWaler retains donor credit; preserve 6ed6 repairs. This claim does not transfer root submission ownership. Prior source repair was explicitly released and no competing exact claim was observed.

Scope refinement (sess-20261209-2331-b239, 2026-12-10T00:34Z): the already dependency-blocked `CardinalForestUniversality.lean` contains the same unwrapped `InvImage.wf` value assigned to `WellFoundedLT X` (line 30 at exact PR head). CLAIMED by b239 only for the corresponding constructor wrapper, alongside the existing two identical direct-error fixes. This is a concrete blocked-module repair discovered during the owned five-error audit; no theorem statement or additional root scope is taken. The replacement must remain pending the complete original strict graph check.
