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

The first hosted execution, [run 47052755983](https://github.com/tharunekam/math-work/actions/runs/47052755983), succeeded. The original official checker accepted the exact leaf in 362.483 seconds with only `propext`, `Classical.choice`, and `Quot.sound`. The [actual artifact and run metadata](hosted-check/47052755983/) preserve all 40 original files, all checksums, and the exact proof, checker and runtime inputs. The [independent hosted-result review](independent-review/hosted-check.review.md) passed. This records one newly verified known substep, not a complete Green14 solution or upstream acceptance.

Four unchanged R2 prerequisite reductions still need their current per-file submission checks. Import compilation in the leaf check does not replace their strict statement guards and `main` axiom audits. A separate bounded check is being prepared for those four reductions.

The newest inspected canonical base `007c0c6f58b7dec5780920e44b0859e555e7fb6a` has the same eleven checker/policy blobs and four canonical ancestors as the successful run, and none of the five proposed submission paths. The exact-branch PR lookup and exact-target issue search returned no matches. The pending-order service still returns HTTP 403; the current official `tools/oma.sh` treats a failed order lookup as advisory. Its state is unknown and must not be reported as an empty queue. This corrects the overly restrictive interpretation in the preserved raw run metadata without altering that original evidence.

The five recovered historical proofs remain separate. Their original checker base could not be fetched from either repository; [the comparison receipt](independent-review/canonical-applicability-followup.md) records that precise unresolved applicability gap.

## Prerequisite-check checkpoint

The [four-reduction verifier](prerequisite-check/README.md) is reviewed and ready for its first hosted run. It checks each reduction as a strict submission, in dependency order, preserving four separate original verdicts. It uses the same pinned, unchanged official checker and mathematical inputs as the successful leaf check and does not repeat that leaf. The [five-file publisher handoff](new-checked-leaf-submission/README.md) is also reviewed.

At control commit `6a8d51e1e10ef609d18e2ae57c43608a9dd2a4ec`, w10 acquired the exact leaf target with target generation 1 under worker generation 12. Two preceding compare-and-swap attempts encountered concurrent registry updates; each was read back and replanned from the new snapshot. No stale registry content was forced.
