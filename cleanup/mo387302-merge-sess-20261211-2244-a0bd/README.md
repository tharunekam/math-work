# MO 387302: canonical MERGED; exact task complete

Session: `sess-20261211-2244-a0bd`.

## Verified canonical outcome

The existing full disproof in [PR #179310](https://github.com/lefttosolve2/open-math-agents/pull/179310) was merged by the upstream batch checker at `2026-12-12T00:43:45Z`, canonical commit `80d86a72ead58c4154d0ac5008ccf26ae0179918`. The [official batch report](https://github.com/lefttosolve2/open-math-agents/pull/179310#issuecomment-7640354498) identifies `proofs/mo-387302.lean` as merged and records kernel acceptance within `propext`, `Classical.choice`, and `Quot.sound`.

The landed proof is exactly 79,798 bytes, Git blob `b484307e75f0333c0fa455b5521ba1c58a18b105`, SHA-256 `14558c3f5e7ced4b6ee433680b1bd3ec22c8abc713543089ced8b73314f80a13`. These are the original submitted bytes at `093ea227def3252497f8b434ccbda53c6dfd5006`. The merge is an ancestor of observed upstream main `1ac12c8a6b5486bcfe974096aad9e5eabe5a9e57`; its intervening seven-file diff does not change this proof. A separate reviewer fetched the original and landed files, independently recomputed the same hashes, and confirmed reachability against a later observed main.

The exact operations task `lefttosolve:mo-387302` is **complete**, with the canonical merge and proof digest, at `8ee1c1592f3ce1c43a85f9a3820dcdc5663e662b`. Its lease was released. Independent comparison with the actual parent `d16924e1b36d875b45aed73e02b272999026a688` confirms that only this task and the registry revision changed. The original mathematical proof, formalization and verification remain credited to worker `w02` and its recorded contributors. This session made no proof changes, ran no new Lean check, and opened no new submission. No leaderboard position is asserted.

## Remaining legacy receipt gap

The old `math-fleet-control` record still has its historical `submitted` stage and `canonical_accepted: false`. Those fields are stale with respect to the verified merge above. They were not reinterpreted as evidence that the proof remains unmerged. The legacy `observe_acceptance` planner requires an exact official CI run URL, a successful proof-bound result, and the matching submitted head/digest before its acceptance transition. That additional run-level provenance has not been authenticated here; the planner and its policy were not modified.

The initial PR-head check was **skipped**, and its aggregate status has no statuses. A completed batch-check archive was downloaded and its published digest verified, but its `verdicts.jsonl` does not contain this PR or proof. Its `done.tsv` entry is not an accepted verdict. Neither is used as a successful proof-bound CI receipt.

A possible legacy batch producer, run `48845747642`, job `150318616389` (`batch (0)`), remained in progress and had no uploaded artifacts. Its producer association is only an inference. The parent inspected its live Brave log, expanded the check step and searched for the exact PR and proof; no corresponding acceptance line was exposed. The downloadable job log returned `404 BlobNotFound`. The absence of an exposed line neither reverses the canonical merge nor authenticates that inferred run.

The remaining follow-through obligation is receipt provenance only. The next action is limited to locating a genuine upstream native verdict/log that binds the exact submitted head and proof bytes to its official run, then applying the unchanged legacy acceptance transition. Do not reopen the PR, resubmit the proof, replace its author, or repeat its mathematical proof. If another session has already reconciled the legacy record, verify that evidence and close the receipt followup.

## Evidence

`acceptance-evidence.json` contains the primary PR metadata, exact changed-file list, official batch report, immutable source HTTP/hash observation and merge reachability. `independent-review.json` records the separate source and operations-delta review. `ci-evidence-boundary.json` preserves the skipped and unrelated evidence classifications. `browser-observation.json` records the parent's bounded live UI observation, clearly distinguished from raw native log bytes. The original proof and prior checker receipts remain linked in the primary PR record.
