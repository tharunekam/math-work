# W33 pinned Lean verification

This packet prepares research compilation and final verification on a GitHub Actions runner. The local workspace did not have an installed Lean runtime and ran out of disk during repository inspection. No Lean proof has been checked locally.

## Placement on the worker branch

Branch: `research/math-fleet/w33`

- Copy `w33-lean-verification.yml` to `.github/workflows/w33-lean-verification.yml`.
- Copy `run_verification.py` and `inputs/runtime/elan-init.sh` under `research/math-fleet/workers/w33/runs/20261204T1844Z/verification/`.
- Make `request.json` from `request-template.json` in that same verification directory, and include the actual Lean source files it names.
- Commit the complete packet together. The workflow triggers only on this branch and its exact verification paths. Do not activate the workflow with an empty `sources` array.

## Research compilation

Keep `mode` equal to `explore`. Set `imports` to the exact canonical modules needed by the sources, for example `FormalConjectures.ErdosProblems.«104»`. The driver builds these imports before compiling each source independently.

Each `sources` entry has `path` relative to the verification packet and `sha256` for those exact bytes:

```json
{"path":"sources/Helpers.lean","sha256":"<64 lowercase hexadecimal characters>"}
```

Research files may contain normal diagnostic commands such as `#check` and `#print axioms`. A successful research compile is reported only as `exploratory_compile_passed`, with `official_checked: false`. It is not a final exact-target verification receipt.

## Final exact-target verification

Set `mode` to `official`, use exactly one `sources` entry for the candidate, and add `target_id`. Add `expected_lint` copied from the exact upstream skeleton and catalog identity:

```json
{
  "file": "proofs/<exact-id>.lean",
  "type": "proof",
  "problem": "<exact-id>",
  "theorem": "OMA.solution",
  "target": "type_of% @<exact-upstream-declaration>",
  "imports": "<required-upstream-import>",
  "prerequisite": null
}
```

Use `OMA.disproof` for a refutation. When the target depends on a canonical statement or reduction, set `prerequisite` to its exact canonical path. If lint includes `skipAxiomsOf`, `placeholders`, or `hypotheses`, preserve those exact values too. The driver rejects a target that already has a proof at the pinned canonical commit.

Official mode executes unmodified `python3 -I tools/lint.py proofs/<exact-id>.lean data/catalog.json` and `bash tools/check.sh proofs/<exact-id>.lean <absolute-verdict-path>`. The checker itself performs the root-qualified statement guard and kernel axiom audit. The driver additionally checks the expected target identity, the final nonce-bound axiom report, the candidate hash, unchanged tracked checker sources, and the runtime package commits. It sets `official_checked: true` only after all checks pass.

## Pins and receipts

The workflow and request currently pin canonical main `ddc2d27c5f9695c4af19c9e50c9d6582c510beab`, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean `4.33.1` at compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Before final submission, refresh the canonical pin in both workflow and request if upstream requirements changed, then re-run verification.

The artifact contains the source bytes, request, driver, full stdout and stderr, exact command/exit records, Lean version, runtime package identities, original official verdict when applicable, and checksums. The workflow uses `contents: read`, does not persist checkout credentials, and performs no publication or repository writes.

`harness-validation.json` records local Python syntax and guard tests only. It does not assert that Lean ran.
