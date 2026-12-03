# A187142 exact proof: CLI publication handback

Updated 2026-12-03T15:18:20Z. The finite registered target is completely proved and its original source was accepted by the unmodified official checker. A canonical PR and merge remain unconfirmed.

## Ownership and reconciled state

The foreground Brave publisher has retired. CONTROL commit 1ea9946ced168022846f3a84feca010639f342fb released only oeis-a187142.R1.H1, preserving official_checked and the existing ready marker. The existing coordinated CLI publisher is eligible to consume that marker. Actual pickup has not been observed. A162657.R1.H1.R1.H2 remains with its existing shared intake.

The direct fork branch math-fleet/proof/93f765c5f42d2fa6520c3494b0e2ee19a5eeae7087a41faeb1bf79fc52fb9c72 is still at 68a5d9e4622c792489f37b7f3467c287cc68bbf0 and contains no new proof. All-state exact-head PR lookup returned zero. Two Brave Commit & Push attempts ended Unable to commit; the UI log reports HttpError: Failed to fetch. The native dry-run push failed because this execution shell has no existing GitHub username/authentication. The newer-base expected tree f2eefd8e9a7694bab6ecb7db4b941409e4c68d4a returned HTTP404. No branch ref update followed those object-creation attempts. Unreferenced objects, if any, are not a submission.

## Exact proof and prerequisite

- Target: OMA.R_oeis_a187142_R1.H1 (indices2 through13 only; the infinite parent remains open).
- Destination: proofs/oeis-a187142.R1.H1.lean.
- Immutable source: tharunekam/math-work commit20d5767835e385ccebc3058a6dff796a5099135d, path research/math-fleet/workers/w01/runs/20261203-9b970b7031c0-a187142/proofs/oeis-a187142.R1.H1.lean.
- Source bytes:143373; SHA256:9adf7b52faac80e1b48948b401ae8c663f86d53e3e1b0db9078b1e3f8c773c3e; Git blob:00b446fc0e65399c8ab9ae11630b60a35da1c85f.
- Prerequisite: canonical reductions/oeis-a187142.R1.lean from merged PR139551, plus statements/oeis-a187142.lean. Recheck unchanged target and checker inputs on the new canonical base.
- Ready marker: research/math-fleet/workers/w01/runs/20261203-9b970b7031c0-a187142/publisher-ready.json, committed at306aced90652e638a070908ebe7e1c0469c1182a and reread unchanged (blob5ff6ff2077c8f3ae3c1b4a496def7e53eeacc7b9).

## Checker and independent review receipts

Official source execution: https://github.com/tharunekam/math-work/actions/runs/47065378361 . Verdict accepted; statement guard passed; allowed axioms only propext, Classical.choice, Quot.sound. Accepted receipt and independent review are at math-work commit4f2e37951661707f02162df43ba415a8ec5ebcdc, under research/math-fleet/workers/w01/runs/20261203-9b970b7031c0-a187142/verdict.json and review.json. Verdict SHA256:883ce1ecce8fd251eae95ff23d7cc4c496638e52556f61170c663ec92ef44b86.

Pinned checker f708c6717880edbf799350a04cad219a45585209; formal-conjectures9097e2f90e66d2f6244209cb1c07f7120d17ec53; mathlib0df444a360eaa60ab8c11dca51a86af692955474; Lean4.33.1. This source receipt is not an execution on an as-yet-uncreated fork submission head.

## Complete publication path

On the already authenticated host running the existing publisher, read current fleet guidance and inspect its status with python3 tools/oma_publish.py --status. The current script's default invocation python3 tools/oma_publish.py performs one locked reconciliation/publication pass. Use that existing publisher and ready marker; preserve its lock, fresh all-author occupancy checks, CONTROL fencing and duplicate-PR reconciliation.

Base a clean batch on current lefttosolve2/open-math-agents:main, push exact proof bytes to tharunekam/open-math-agents, run the unmodified checker against the actual resulting fork head, and open one [batch] PR against canonical main. After a timeout, inspect exact refs and existing PRs before retrying. Record completion only with actual successful CI and merged proof/commit evidence.

The sibling a187142-h1.patch and transport-manifest.json are independently roundtripped transport aids. Their local commit72cdab02bebe44600568e430cab1fb53c484f841 was not uploaded or checked as a fork head. The sibling check-fork-head.sh is an exact-head checker driver for the prepared environment; it has not been run on a new fork head. The accepted source and receipt remain the authoritative starting artifact.
