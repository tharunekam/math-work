# Independent retained-source and inactive-gate review: Row726

Reviewer/executor session: `sess-20261214-0603-a4gm`. Original compact source session: `sess-20261214-0600-9a73`. Exact stale-scope takeover: [bf275fa7](https://github.com/tharunekam/math-work/commit/bf275fa7849e1b99ca7ad9ace4e0ca64684c6232).

## Current verdict

**PASS for immutable source and inactive controls. This is not numerical proof acceptance.** The original Row726 source is retained unchanged at `9ca23ca3d1727737c81a06f39f27e8fea1d185b9`. The final inactive control pin is `094cd3f7627c581c75a821082a1933686fb848d8`; all eight selected control/workflow files exactly match the initially reviewed `7921ed06b4ed1436fd126f65c15f9b20959e9b24` bytes. The intervening change preserves a raw Git-stderr archival carriage return and does not change proof or gate behavior.

The accepted result remains contingent on one actual terminal full CI run with the exact compiled source/object, clean streams, resource receipts, named axiom reports and separate native replay evidence. No local Lean run, witness generation or proof-source replacement was performed by this reviewer.

## Original identity and unweakened contracts

The exact original is packet 726, ordinary table index 518, base 16693, exponent 53 and cutoff exponent 45. Original `CellOrdinary16693.lean` at `61fa3e91347285df3e135ed9ecc204f34b9a0f56` has SHA-256 `39caeea7050c2fb055eb770e6212bd61e5efa285929410ddf04915c4085c1056`, Git blob `a3ef281d1ea60792df907bd80e79fbf09f0dfc25`, and 1210 UTF-8 bytes.

I independently fetched all 39 pinned mathematical source records and compared each exact Git blob, byte length and SHA-256. Both original hexadecimal occurrences, the checkpoint cell and the full-literal audit statements agree with the immutable original manifest and header. The three closed literal contracts assert:

- Exact ordinary table position518/base 16693 with the complete original cell.
- `WitegNumericInstructions.test .ordinary 16693 <original full cell> = true`.
- `(WitegForest.searchMode 16693 53 .ordinary).unresolved = 0`.

The retained `E1052Session9a73.Row726` namespace, original source session, original claim `1c7d5320e58b28e03e4db80deb68a2ffb5b50080`, verifier and certificate credits remain distinct from the new executor and takeover claim.

## Complete compact chain

The unchanged Frontier module reconstructs all pending right siblings and every original state field. Invalid paths reject. Each check compares the complete original bounded advance result; a path supplies no proof of skipped work. The original root remains depth 55 with state 2048, factors[31, 223, 607] and Fraction.one. Original filter, price cache, configuration and all four guard obligations remain explicit.

There are 28 compact paths and 27 exact transitions, with offsets 0, 32,…, 832, 861. Independent packed-tail enumeration of the unchanged `cell >>> 7` yields858 encoded actions. The final chain covers861 actions, retaining the three zero-opcode actions beyond the encoded certificate. The last segment has 29 units of fuel and reaches the empty frontier with code zero. All27 transitions occur exactly once in the final composition.

Four batch files contain the original segment theorem bodies byte-for-byte, grouped 8+8+8+3. The selected import closure has 12 modules: four foundational modules, Checkpoints, four batches, Final, the exact literal audit and the complete named audit. Every selected non-core import is present earlier in that order. No extra numerical premise or weakened statement appears.

Final source SHA-256 is `50f1d3b90a18789dfc71fcc3d6d7385491d8a3a4bd7c6bcd3f6a4811b55f0904`. The actual row-specific non-import SHA-256 is `1cc91b77e0338bdc83667d6a7d1370271a1102ccfe7ef8715e7043e2fc61ea82`; the generated manifest binds that exact value.

## Independent gate adaptation review

The baseline is the authenticated original Row721 control `404791a3d937467c48a466fce02c4a9af6be309b`, whose actual run and downloaded artifact have separately passed complete independent reconciliation. I reproduced every documented change forward and backward against independently fetched baseline bytes:

| File | Exact substitutions | Result |
| --- | ---: | --- |
| verify.py |19 | Exact forward and reverse byte equality |
| export.py |3 | Exact forward and reverse byte equality |
| prepared-workflow.yml |10 | Exact forward and reverse byte equality |
| build-manifest.py |9 | Exact forward and reverse byte equality |
| install-lean.sh |0 | Byte-identical original installer |

The driver changes identify the new row, original source literals/indices, executor/claim, owned paths and output labels. The offline builder separately preserves original source provenance and requires the exact immutable source checkpoint. No proof evaluator, resource ceiling, cleanup rule, source scanner, exact-output parser, named audit, failure rule or native replay behavior changes.

Driver SHA-256 is `cd8ee94888da2026935df7a5b1e8fcf736083dfdbcd761ac6afda977e0964ead`; manifest SHA-256 is `5dcb85cc803351e7c0624d8954cb66cecaf1a9d9a695cc1b6bda39b647898523`. All source/body/boundary records in the manifest equal the independently fetched original packet. The installed workflow equals its prepared copy and retains pinned checkout/upload actions, the exact push commit, read-only permissions, no cancellation, isolated source-only object staging, failed-by-default receipts, always-export and always-preserve steps. The review launch is disabled.

The required full run has 12 strict source compilations, 12 separate target native replays, plus installer/version commands:26 recorded commands. The two named audits must report 68 unique theorem names and 82 occurrences, because the14 final/literal names also occur in the complete audit. The original standard axiom allowlist remains exact.

Compiler flags remain `--trust=0 -j1 -M3500 -DElab.async=false -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false --json`. The Lean 4.33.1 archive, compiler commit and exact compiler/checker hashes are unchanged. Limits remain 3500 MiB heap and sampled/wait4 RSS, 300 seconds per command, 2700 seconds total and 32 MiB output. Each custom module is freshly built, then checked by a separate `leanchecker -v MODULE` process. This is target-only replay; no `--fresh` or stock-checker result is inferred.

## Preserved original failure and observer history

The original direct-cell compilation remains a failed command: exit 1 after 55.833552 seconds, with its original excessive-memory diagnostic, sampled RSS, limits and raw hashes preserved in `source-review.json`. Its original collector classification is not rewritten.

The first source-review observer incorrectly compared the packet’s common symbolic-template hash to the current row’s literal non-import hash. The same template hash `efee4642…` occurs in both original721 and 726 packets; each actual Final has a distinct row-specific non-import hash, as the original baseline gate correctly computes. The observer was corrected to require unchanged full immutable Final source and shared template provenance separately, then compute and check the actual row-specific hash against the new gate. Both source-review versions and the correction record are retained. No original source, gate or proof acceptance changed.

A final prepared-workflow read initially threw an opaque connector error; an accidentally formatted error-string path returned404. A correctly targeted retry then matched the exact immutable blob and content. The parallel request failure and successful readback are retained in the gate-review record. These were read-only observer operations.

## Files and scope

`source-review.json` records all 39 source bindings, complete chain metadata, original failure details and closed-contract checks. `gate-review.json` records the exact forward/inverse transformations, final control pin, source provenance and mandatory future runtime gates. `source-review.js` is the pure static comparison function used with the independently fetched source records; its earlier version and metadata correction remain available.

This directory changes no mathematical source, original evidence, active workflow or ownership ledger. Whole H3, root theorem, stock Open Math Agents result, upstream publication and numerical row acceptance remain outside this static review.
