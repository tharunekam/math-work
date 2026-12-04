# C3333 independent Lean helper verification

Prepared locally for root review; no hosted or local Lean run has been launched.

Copy this directory's packet files to:

`verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean/`

Copy `replay.yml` to:

`.github/workflows/c3333-independent-lean.yml`

Use only branch:

`verification/math-fleet/20261204-c3333-53e3f53c6189`

The parent coordinator must first permit GitHub access after the shared cooldown. A push touching one of the listed exact paths on this branch triggers the job. This packet makes no remote change by itself.

The job checks the five original modules pinned to `d29d7f9d190fbd19a99c676c38194ee0cb184cfe`, followed by unchanged `Unit446Review` and `Component35Review`. All seven modules and all 53 theorem axiom reports must pass. Successful output is `research-helper-receipt.json` with `helper_check_passed: true`, while `official_checked`, `full_root_accepted` and `publication_ready` remain false.

Read `SOURCE_REVIEW.md` for exact pins, mathematical scope, isolation, bounds and static validation. `helper-request.json` is the machine-readable source/declaration inventory. `source-provenance.json` links the original sources and saved runtime evidence. `STATIC_REVIEW.json` records only local preparation checks. `MANIFEST.json` binds the complete prepared packet; it is not a Lean verdict.
