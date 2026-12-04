## Why

The full Pattern module exceeded the hosted memory limit while eleven other bridge modules compiled successfully. Exact source-prefix diagnostics now locate the first observed failure boundary between the transpose bound and the added transpose-involution block.

## Observed results

| Request | Actual outcome |
|---|---|
| [Prefix V1, run 47269846582](https://github.com/tharunekam/math-work/actions/runs/47269846582) | Passed all 4 modules / 65 reports. Prefix A took 4.605 seconds; Prefix B including catalogIndex_bounded took 20.219 seconds. No recorded limit/OOM events. |
| [Prefix V2, run 47272520641](https://github.com/tharunekam/math-work/actions/runs/47272520641) | Failed overall. Geometry, PhysicalSymmetry and Prefix C passed, producing 64 partial reports. C through transposeRaw_bounded took 32.830 seconds. D adding the transposeIndex definition/involution block was killed after 47.640 seconds with an OOM event; E was killed after 47.042 seconds with a separate OOM event. |

The diagnostic copies do not add distinct mathematical claims or establish acceptance of the full 24-theorem Pattern module.

## Evidence and changes

This PR adds the exact two diagnostic requests, prefix construction/source packets, dedicated workflow, and complete genuine result archives. Each result retains raw receipt bytes, full artifact ZIP, logs, source identities, compiler ledger, axiom reports, integrity reviews, and Git readback evidence.

- V1 result archive: `16e1692de59c46459370b68f076c35d33704272f`; raw receipt SHA-256 `c39f87a19ca1893f76789a2fc5d1d8597dacb1377cd4b8ae4204a0e6590738c7`; artifact `8bc263b123f7f1d989b51d1ad2c8e28d74de000c917fd4fa5c420cf01f9205e6`.
- V2 result archive: `bdb3ee41d83fdbe5656002fe2fc530c5087e94a3`; checked source `6aef4870d16b302016dbd51dbb19d425e656411f`; raw receipt `1fb935b2e54ef58c1c06aeab5892a6be0f512deb77eff2c0edbd4a6ea1f484f2`; artifact `90f91012b2eb86b10a05e61b9cff34408f4edb0e0bdf2b3d0f264f8a3dd3c300`.

All added Git blobs, modes and sizes were verified. The source statements and literal tables are unchanged. Each prefix keeps its 180-second cap, with the same 1,320-second source plus 180-second audit budgets.

A parity-based full-source repair is being prepared from this observed failure. No repair outcome is claimed here.

## Integration scope

Changes remain within this verifier's archive prefix and dedicated diagnostic workflow. Target-state, publication-intent and lease files are outside this change. Full A214294 acceptance and publication readiness remain false.

Prior internal PR #76 is already merged. Original MO341854 and MO503885 submissions retain their existing publication owner and canonical PR #177886 and PR #179759. Both were open in the latest observation. This internal integration makes no upstream-merge claim.
