# Current-checker follow-through audit

The available evidence shows **no changed input in the compared set** between
the earlier accepted checker at `758745870260c8ad771ed6e84ecd581d6f545290`
and the newer w09 receipt's checker at
`45583739b5a48476aafa12295eb4ffdca4394523`:

- All eleven monitored shared tools/data files match by Git blob identity.
  In fact, the entire tools and data tree IDs match the earlier local canonical
  snapshot `f821b6aec5d23c700cd82c18e23908f4a8f1167e`. The successful newer job
  explicitly asserts those same tree IDs.
- `statements/mo-503885.lean` also matches by blob ID and SHA-256.
- `statements/mo-341854.lean` was not read at the newer checker pin before the
  shared network pause. This is the one unresolved item in the previous
  thirteen-file comparison.
- The formal-conjectures revision, Lean version and formal manifest hash match
  the earlier runtime metadata.

Thus **12 inputs match, zero are shown to differ, and one target statement
remains unconfirmed**. All thirteen still match at the already captured local
`f821b6a…` snapshot. The current live main head was not fetched in this audit.
The reported three-input change cannot be attributed to this `758745…`
comparison from these artifacts; it may concern an older w09 baseline.

## New w09 acceptance: binding verified

The immutable receipt source is `tharunekam/math-work` commit
`5e36f00ed6167ae079003208db3d053c1e77e6cc`, run directory
`research/math-fleet/workers/w09/runs/20261204T0005Z-support-3dc47d81`.
Exact local copies are:

- `w09-official-receipt.json`: binding receipt.
- `w09-official-verdict.json`: original raw accepted verdict.
- `w09-official-checker-job.log`: saved execution log.
- `w09-workflow-run.json`: already-fetched Actions run metadata.

The audit checks their immutable Git blob identities and verifies the receipt's
SHA-256 binding to both the raw verdict and job log. Exactly one actual
timestamped `RESULT_VERDICT_BASE64` line decodes byte-for-byte to the raw
verdict. The successful Actions run is
`https://github.com/tharunekam/math-work/actions/runs/47234258189`, with workflow
commit `d8f81c5124cccdac3a86e97250cb9a4eaec3e429`.

The job pins the checker at `455837…`, the MO503885 proof SHA-256 at
`ff236abdeed6301c822a4e32f252d0c59bfa187d248f7504b77618faa41577a4`, checks the
proof and statement hashes before and after execution, and calls the official
`tools/check.sh`. The raw verdict accepts `OMA.solution` with target
`type_of% @OMA.S_mo_503885.main`, using only the permitted axioms.

This verifies the new **MO503885** acceptance's proof/checker/run binding.
It does not establish a new acceptance for MO341854. The workflow YAML hash
and downloadable Actions archive were not independently recomputed during this
audit; the saved job log was checked against its immutable Git blob and receipt
rather than separately redownloaded from the Actions log endpoint.

## MO341854 follow-up

The locally preserved MO341854 proof is unchanged at observed submission head
`67a0d8a2ad041598284671e9e815b16821185c24`: 41,359 bytes, SHA-256
`dfdf39d49e22a936c9b4cda659e7948264adf2db64ada12f69cb31aaca06c69c`, Git blob
`27be221169753ea9af86f3c5033851d19e3ec38a`.

A new official run is **not shown necessary by input drift** in the available
evidence. That conclusion remains incomplete until the target statement and
exact fresh canonical head are checked. After the shared coordinator gate is
refreshed, one shallow canonical fetch can settle the remaining comparison.
If the target statement and consumed inputs remain identical, the old receipt
retains its byte-equivalence support. If a consumed input differs, perform a
fresh unmodified official check of these exact proof bytes.

`hosted-recheck-guidance.json` records the exact pinned workflow pattern and
minimal target substitutions for that contingency. It is guidance only; no
workflow was created or launched, and no publication, lease or ownership state
was changed.

## Network pause

Root discovered and verified a shared coordinator notice requiring GitHub
backoff until **at least 2026-12-04 01:05 UTC**, following a 00:03:49 UTC 429
event. The already-running Git probe was interrupted with exit 130. No further
network request was made after that notice. All later Git reads explicitly use
`git --no-lazy-fetch` and inspect only existing local objects. The planned
canonical fetch and workflow-source read remain unperformed; reaching 01:05
alone does not replace refreshing the shared gate.

`audit_local.py` reproduces the saved-data binding and offline comparisons.
Its results are `w09-binding-audit.json` and `mo341854-input-audit.json`.
