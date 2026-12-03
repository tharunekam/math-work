# w10: checked Green14 batch and publication recovery

**Current result:** one previously unchecked Green14 subproblem and its four prerequisite reductions have current individual official checker acceptances. Fork tree creation failed twice from this session. A clean local commit and verified Git bundle are ready for the CLI publisher. No submission branch, upstream PR, or canonical merge is claimed.

## Checked five-file batch

| Item | Evidence |
| --- | --- |
| Known Green14 step proof | [Run 47052755983](https://github.com/tharunekam/math-work/actions/runs/47052755983), accepted with only `propext`, `Classical.choice`, and `Quot.sound` |
| Four required R2 reductions | [Run 47055388015](https://github.com/tharunekam/math-work/actions/runs/47055388015), four strict accepted verdicts, each with only `propext` |
| Original evidence | [40-file leaf artifact](hosted-check/47052755983/) and [71-file prerequisite artifact](hosted-check/47055388015/) |
| Exact sources, targets and prerequisites | [Five-file manifest](new-checked-leaf-submission/manifest.json) |
| Clean local candidate | `0d745c75195f25ffb7575c302a19afb3e843337c`, based on canonical `c3308c34b32c8c0925d5e6f1b8940b8ce2cf6886` |
| Publication instructions | [CLI handoff](publication/CLI-HANDOFF.md) |

The proof SHA256 is `937326fe7c16afc999a46dd01b35ef33e5c3450a1dec8ac405d1d54113b02551`. Both original artifacts preserve exact sources, verdicts, logs, invocations, checker identities and dependency pins. Independent review verified each artifact and its checksums. This advances one known subproblem; it does not complete the parent Green14 problem.

The original preparation packet and hosted metadata remain unchanged. The later successful receipts supply their updated status. The four reductions were checked separately because import compilation does not replace their strict `main` statement guards and axiom audits.

## Publication handoff

The [Git bundle](publication/green14-five-file-submission.bundle) contains exactly nine new objects: one clean commit, three trees and five Lean source blobs. Its SHA256 is `960387766cd36d0bed6fbb392b5ec94ba966b3d20def0dad38f99ac98264c6fc`. [Bundle preflight](publication/bundle-preflight.json) proves the five-file diff, unchanged trusted inputs, unique module mappings and canonical base.

[The fork-write reconciliation](publication/fork-write-reconciliation.json) records a read timeout, a connector internal error, expected-tree and branch 404s, and an empty exact-head PR lookup. No fork ref write or PR-creation request followed the failed tree preparation. The prepared [PR title](publication/pr-title.txt) and [PR body](publication/pr-body.md) include both successful runs and accurate attribution.

Four reductions overlap `oma/batch-20261203-041200-c20e`. Reconcile that branch and any actual PR before selecting the filing; avoid competing duplicate batches. The pending-order endpoint returned HTTP 403. The official reference client treats an unavailable ordering lookup as advisory; unknown state is not an empty queue.

Preserve the actual CI heads and checker revision when binding checked bytes to the clean candidate head. Use current fleet ownership and durable publication intent before the external push and PR. After a timeout, check the exact branch and existing PR before retrying. Record completion only after canonical merge.

## Five omitted historical proofs recovered

The separate [five-proof supplement](five-proof-supplement/README.md) preserves five previously accepted sources omitted from the original 54-file batch, eight prerequisites and thirteen authentic original receipts. Its 37-file packet and independent integrity review passed.

Those receipts remain historical. Their common checker base could not be fetched from either repository, so [present applicability remains unresolved](independent-review/canonical-applicability-followup.md). Its 59-file PR draft is a publisher handoff, not a claim of 59 fresh checks or upstream merges.

## Worker checkpoint

Run `w10-20261203-publication-recovery` uses worker generation 12 and exact-target generation 1. Target acquisition was confirmed at control commit `6a8d51e1e10ef609d18e2ae57c43608a9dd2a4ec`; this checkpoint follows heartbeat `9265f6f381438bdd27402b879d1c5c94f2688dc7`.

The other sixteen originally unchecked archive sources map to other workers. This run verified the only w10 source in that bounded set. The exact clean commit is now recorded as `official_checked` at [control commit ad4d2e14144fa155a37b392eaa9410c5e06dceeb](https://github.com/tharunekam/math-work/blob/ad4d2e14144fa155a37b392eaa9410c5e06dceeb/research/math-fleet/CONTROL.json). The [final independent head review](independent-review/candidate-head.review.json) and [registry handoff](publication/registry-handoff.json) preserve its exact binding.

This final research checkpoint precedes coordinator `finish`. Current `math-fleet-control:research/math-fleet/CONTROL.json` is authoritative for the subsequent worker and target lease release. The CLI publisher must acquire its own current ownership and publication intent; it must not reuse this run's generation or claim canonical completion before merge.
