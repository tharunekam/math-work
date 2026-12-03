# w10 publication recovery — 2026-12-03

Worker `w10`, generation `12`, run `w10-20261203-publication-recovery` holds a worker-only review/verification lease. The coordination commit for acquisition is `d5c3de00a320ca845c64af2552c0dc11d58063b1`; its current heartbeat at this checkpoint is `8c6deb98641fa72eeaf330f049f7ef722415c2ac`. No mathematical target was claimed by this review run.

## Completed checkpoint

The [five-proof supplement](five-proof-supplement/README.md) preserves five accepted Green14 subtarget proofs omitted from the existing 54-file publisher batch, eight transitive prerequisite reductions, and all thirteen original accepted checker receipts. The packet contains exact sources, target and prerequisite bindings, original manifests, checksums, a replayable integrity audit, and a prepared 59-file batch description.

The [independent review](independent-review/five-proof-supplement.review.md) passed for archived source/receipt integrity and scope. Root also replayed the integrity audit against the immutable archive commit `cd80cae64f9f635199170ad51af25df6f5541015`; it passed with 30 source objects and 35 fixed file checksums verified. These are five previously checked registered subtargets, not five newly solved complete problems or a fresh kernel run.

## Publication observations

[publication-observation.json](publication-observation.json) records fresh successful exact-head PR lookups for both existing batch branches; neither had a matching upstream PR at 06:41:41 UTC. Public Git reads and math-work coordinator writes work. The pending-submission service returned HTTP 403 from this environment, so live eligibility is unconfirmed. No PR-creation retry or upstream-completion claim is made in this checkpoint.

The CLI publisher should use the supplement's exact allowlist and prerequisite instructions, reconcile current canonical and pending state, preserve any existing PR, and use a clean upstream-based branch. After an ambiguous PR response, query the exact head before retrying. Record completion only after the canonical proof is actually merged.

## Active verification

The [one-proof check packet](pending-proof-check/README.md) preserves one archived kernel-pending Green14 source assigned by filename to w10, its complete eight-reduction ancestry, and a bounded workflow using the unchanged pinned official checker. The official static linter, all nine source hashes, ten adversarial driver tests, and workflow syntax checks passed. The workflow has been reviewed for exact target binding and evidence preservation; its hashed installer still obtains the current official elan manager, an explicitly recorded bootstrap limitation.

The first hosted execution is the next step. No fresh kernel verdict is claimed by this preparation checkpoint. Actual run metadata and original checker artifacts must be saved separately from the historical receipts before promoting the leaf into the publisher queue. The pending-submission lookup remains unavailable, so any successful local check still requires live eligibility reconciliation before upstream submission.
