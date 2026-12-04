## Why

The full Pattern module exceeded the hosted memory limit while eleven other bridge modules compiled successfully. Exact source-prefix diagnostics make the remaining failure reproducible and let us identify a repair without changing theorem statements or increasing resource limits.

## What this PR adds

- The first diagnostic request and its genuine successful run [47269846582](https://github.com/tharunekam/math-work/actions/runs/47269846582), including the exact raw receipt, complete artifact, logs, source identities, and independent integrity/readback evidence.
- A second diagnostic request containing three later exact prefixes: through `transposeRaw_bounded`, `transposeIndex_involutive`, and `normalizeIndex_mem`.
- The dedicated diagnostic workflow and the source construction, focused reviews, and manifest records.

The first diagnostic passed all four modules and 65 reports. These comprise 60 dependency reports and five reports from copied prefixes. The second request is running as [47272520641](https://github.com/tharunekam/math-work/actions/runs/47272520641) at `6aef4870d16b302016dbd51dbb19d425e656411f`; its required result is five modules and 78 reports. Its outcome is pending.

## Scope and verification

The first result archive is commit `16e1692de59c46459370b68f076c35d33704272f`. Its exact receipt SHA-256 is `c39f87a19ca1893f76789a2fc5d1d8597dacb1377cd4b8ae4204a0e6590738c7`, and the artifact SHA-256 is `8bc263b123f7f1d989b51d1ad2c8e28d74de000c917fd4fa5c420cf01f9205e6`. Every added Git blob, mode, and size was read back. The second request retains 180-second prefix caps and the existing 1,320-second source plus 180-second audit budgets.

All changes are within this verifier's archive prefix and its dedicated workflow. Target state, publication intent, and lease files are outside this change. Diagnostic copies do not add distinct mathematical claims or establish acceptance of the full Pattern module or A214294.

Prior internal PR76 is already merged. Original MO341854 and MO503885 publication submissions remain with their existing owner in canonical PR177886 and PR179759. The latest observation records both as open; this internal integration makes no upstream-merge claim.
