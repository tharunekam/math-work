# Fin10 geometry verification

Session: `sess-20261214-0602-3kmy`. Scope: `fin10_geometry_closure_3kmy`.

This is a research verification gate for the original ten-vertex geometry closure. The independent contract retains all 1,006 `Good` premises. A passing result does not establish the unconditional ten-vertex donor, its 59-support application, the registered sixteen-vertex H2 target, or the Erdős 128 root.

The request binds one immutable source commit and tree, all 57 source files, an independently written `GeometryContracts3kmy` module, the exact named theorem list, the historical common-object provenance, and all executable harness files. All source files are staged from that commit, with SHA-256, Git blob and byte-length checks. The literal contract is checked against both its committed source and the frozen request. Source scanning rejects explicit placeholders, custom axioms, unsafe declarations, native decision proofs and `#eval` constructs.

## Verification modes

Eight original common modules are imported from the exact authenticated historical artifact. Their sources and compiled bytes remain unchanged so the later numerical shard closure can use the same dependencies. The original commands and six lint warnings are retained honestly. The historical compile is not described as warnings-as-errors or as a historical independent kernel check. Each imported object receives a new, separate `leanchecker` process under the pinned runtime.

The remaining 49 geometry modules and the independent contract receive new synchronous compilations with `-j1 -DElab.async=false -DwarningAsError=true`, followed individually by a separate fresh `leanchecker`. Thus the complete gate performs 50 strict compilations and 58 fresh kernel checks. A final fresh import prints axioms for every frozen named target and allows only `propext`, `Classical.choice`, and `Quot.sound`. Every attempted compiler/kernel process records its exact command, timestamps, exit status, stdout and stderr bytes and their hashes. Failed runs also retain their receipts.

`common.py`, `prepare.py`, and `pins.json` are byte-identical to the accepted 82f0 MeshRepair harness at `a991adec6983f51fe0ec5fb83b347695916df93a`. Preparation verifies the official Lean release archive SHA-256, Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and all nine package revisions including Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. All original source imports include `Mathlib`, so the genuine full Mathlib cache is required. No local installation or historical Mathlib cache is reused.

## Freeze and activation

First commit the reviewed source packet, literal guard, historical reuse specification, and harness. Then freeze that existing commit:

```bash
python3 -I verification/erdos128/session-3kmy/harness/freeze.py \
  --repository . \
  --source-commit <full-source-commit> \
  --draft verification/erdos128/session-3kmy/geometry/source-manifest.json \
  --output verification/erdos128/session-3kmy/harness/requests/geometry.json \
  --active-output verification/erdos128/session-3kmy/harness/active.draft.json
```

`freeze.py` refuses a different local harness, mismatched source bytes, a changed contract, missing source modules, or an active selector output. It performs no Git write, push, workflow activation or proof check. The parent session reviews the frozen request, copies the draft selector to `active.json`, and installs the separately prepared workflow at its claimed workflow path.

`prepared-workflow.yml` in the parent directory is inert. Its activation template triggers only the exact swarm branch and its own workflow or active selector. Repository permissions are read-only (`contents` and `actions`); the token is used only to retrieve the two pinned historical artifacts and is removed from compiler/kernel subprocess environments. The workflow always uploads the environment and verification receipts, including failures.

No passing receipt exists merely because this harness or a frozen request has been written.
