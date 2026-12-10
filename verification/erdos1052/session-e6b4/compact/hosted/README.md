# Hosted compact cofactor regression: accepted

[Run 48435039229](https://github.com/tharunekam/math-work/actions/runs/48435039229) / [job 148771463645](https://github.com/tharunekam/math-work/actions/runs/48435039229/job/148771463645) completed successfully on exact source commit `fcf4232665c0d6646e3cfbb0eda6b23a510952f6`. The downloaded artifact and its raw receipt reconcile with the previously accepted local compact packet.

## Verification

| Gate | Result |
| --- | --- |
| Strict source compilation | 25 of 25 exit 0, with `-DElab.async=false` and `-DwarningAsError=true` |
| Independent kernel replay | 25 of 25 expected `leanchecker --verbose` calls exit 0 |
| Toolchain and source pins | All three recorded commands exit 0 and match the pinned Lean, formal-conjectures and Mathlib revisions |
| Exact original type / named axiom audit | All nine actual output lines equal the local accepted audit; every theorem uses exactly `propext`, `Classical.choice` and `Quot.sound` |
| Command completeness | All 53 commands occur in the expected order in the receipt and also appear in the live job log |
| Final receipt | `complete: true`; all 53 exits are zero; all stderr fields are empty |

The source archive and manifest remain byte-for-byte identical to the local inputs. The production runner at the exact hosted commit has SHA-256 `2bbafb787b2e383737c7068c0eecc1d9151a563a34d1315eb6a8ed0092549fab`, matching the locally accepted runner. The 25 original sources were rehashed from the pinned Git archive. All 25 hosted derived-source hash records match actual source bytes in the accepted local native archive. The endpoint repairs and the reversible 31 unused-proof-binder renamings match the local records exactly.

All 25 **recorded main-object hashes** also equal the local accepted hashes. The recorded command durations sum to 286.579 seconds; this excludes workflow setup and cache restoration.

## Immutable evidence

| Item | SHA-256 |
| --- | --- |
| Downloaded ZIP, artifact `16352440569`, 7,336 bytes | `10d644cfd5971fbe073e555f91ca2a1636a41996150dabfe5a2e4fd8ffbe35b4` |
| Raw hosted receipt | `e6f32f1da8277b9353b4f81698b8b1d0171d1af50ba5bd6869cb758e8a378fa5` |
| Original compact source archive | `94505b8d9a59d3c896d4d5579f95e179d22032173fbb1aefaff3d02128e3b671` |
| Original compact manifest | `e93f9b4943eb28161056dcd19b071cde200b40fef5cdda7ce8a9f4d8263bf9e5` |
| Accepted local receipt used for comparison | `757520c825c4bc8c21a5f0bf8285b1515264db384ccfa5a4e537f7ca8ced5ecc` |

The ZIP digest was independently recomputed and equals GitHub's artifact digest. Its four members are preserved in `canonical-r1-cofactors-48435039229.zip`; the exact receipt is extracted at `raw/compact/compact-receipt.json`. `live-metadata.json`, `job.log`, the pinned runner/manifest/workflow copies, and `reconciliation.json` retain the audit evidence.

Pins: Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Windows x86-64; formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

## Evidence scope

The hosted ZIP includes receipts and toolchain/cache logs, not derived sources or native object facets. Hosted source hash declarations were reconciled with byte-verified local sources and the exact Git inputs. Hosted native facets were not downloaded or independently rehashed. No Lean invocation, H3 run, cache mutation, source repair or remote write was performed for this reconciliation. The result corroborates the existing nine compact cofactor research theorems; the registered H3 check retains its separate status.
