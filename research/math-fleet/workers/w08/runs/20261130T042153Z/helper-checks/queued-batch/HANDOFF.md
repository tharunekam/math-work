# Combined w08 research-helper queue handoff

## Ready request

`combined-request.json` is a complete, sendable request under the unmodified deployed adapter at commit `07f9d72997d451b8e1d0f7c9b3d721968a642eca`. It contains only two reviewed Mathlib helpers:

| Helper | Selected source declarations | Immutable source and guard commit |
| --- | ---: | --- |
| GovernorTransfer | 5 | `2c56b8d555b7c060d331d0a9ee49091bcfaf534b` |
| CompactCounterexample | 4 | `6e7d13feec13421e578c472d56b6feff87869bf9` |

Request SHA256: `53d013d9e3905cf90dc8f8296d99d2e8c098b621a15593f8fc38f61685776241`.

Combined verification key: `219a228f42b48349f27fdf67a5c047db8902ab0234a90b50ff25687540bba50d`.

The request uses real published commits, exact canonical worker paths, Git blobs and SHA256 identities. There are no null or invented identities. All four GitHub tree entries are regular nonexecutable `100644` files. The input total is 15,285 bytes.

## Offline validation completed

`validate_offline.py` imports the exact deployed adapter and invokes only its pure request, blob, source-policy, assembly and identity functions. It invokes no adapter phase, Git subprocess, runtime installer, Lean compiler, workflow dispatcher, or axiom parser with synthetic output.

All request fields, input limits, SHA256 values, Git blob identities, immutable tree modes and sizes, remote/local byte equality, restricted imports, lexical source policy and root-qualified guard references passed. The nine named source statements have nine explicitly typed guards. The exact generated assemblies and audit suffixes are retained under the two helper subdirectories. A real run must return all eighteen source/guard axiom reports.

`OFFLINE_VALIDATION.json` records the full results, actual adapter hash, runtime pins, expected assembly hashes, per-helper deduplication keys and review hashes. `PUBLISHED_REVIEW_PROVENANCE.json` additionally binds all six included source-review and prefix-provenance records to their actual published Git trees. The source/guard semantic reviews are unchanged.

This is not a compiler or axiom verdict. No helper has been kernel checked by this offline operation, and no catalog acceptance follows from it.

## Queue ownership and duplicate handling

Please propose only `research/math-fleet/helper-verifier/request.json` with these exact request bytes against the live w10 branch. The current w10 owner controls consumption. Its actual execution must preserve the deployed single-nonmerge-request-commit rule and existing workflow/event checks. This handoff does not change its branch, lease, request or workflow and does not cancel an active run.

At the recorded live snapshot, w10 remained at `07f9d72997d451b8e1d0f7c9b3d721968a642eca` with the A086811 rational-integrality request. Neither new helper's source/guard pair matched that request. The prior GovernorTransfer-only proposal at `8d4694137dee19edf3459d7d58f61c223a0efcaf` should be consumed through this combined proposal, not executed separately and then repeated here. Refresh individual identities at execution: if GovernorTransfer has already run, retain its evidence and queue only the remaining compact helper.

The seven checked BoundaryCarry prefix declarations are retained as dependencies, not selected or counted as new work. ProgressionObstruction remains excluded because its exact existing request is retained by the live w06 owner. Potential new selected source checks are five governor statements plus four compact statements, with no claim of mathematical novelty.

## Statement scope

GovernorTransfer proves that a consecutive governor run pays every prime at least the window length, and that full divisibility follows from the remaining explicit small-prime payment hypothesis. It does not establish existence or frequency of governor runs.

CompactCounterexample proves only the nondivisibility core at `n = 9541773125`: the central-binomial 17-valuation is zero, `17^4` divides the offset-one term and the three-term window, and consequently the window does not divide the central binomial. Its ordinary extra size/payment properties and the general counterfamily are outside these four guarded statements.

After actual execution, require the preserved run/attempt, immutable inputs, assembled hashes, compiler status, pinned runtime, complete logs and all allowed-axiom reports before changing any status to kernel checked.
