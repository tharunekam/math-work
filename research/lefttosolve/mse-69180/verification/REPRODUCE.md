# Reproducing the MSE69180 certificate

The complete mathematical target is the single existential theorem in `submission/statements/mse-69180.lean`: the same model must satisfy `GoldenLattice`, `Combinatorial`, `GeometryValid` and `SolidSafe`. The submission candidate is `submission/proofs/mse-69180.lean`. Its final theorem has the imported statement's exact type.

**The complete proof passed the unmodified official checker on attempt 4.** The [paired receipt](official/accepted-pair.json) binds both input hashes, the exact theorem and its permitted axiom report. The statement compiled and awaits human translation review. Earlier diagnostic failures remain separate historical evidence. Read `completion-status.json` for the current upstream filing hold.

## Pinned inputs

| Input | Revision |
| --- | --- |
| Original W06 construction and certificates | `851335f56d78650ed78d5cb93aca5b8215d36769` in `tharunekam/math-work` |
| Lean | 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Official checker checkout | `271f40e28ba4df7fa86e8dcaac21c66f0147f7a4` in `lefttosolve2/open-math-agents` |

The primary checker, lint, staging, axiom audit and catalogue files are byte-identical at observed upstream main `4f4c6e8d48ea8bbde08411b30c4de59630b17daf`; see [checker-equivalence.json](checker-equivalence.json). The fixed catalogue and renderer interpretation are described in the [source review](../independent/completion-source-review.md).

## Rebuild the generated pair

Run `python3 packaging/assemble_submission.py` from this problem directory. The script rejects changed partition boundaries, preserves every source declaration, scopes the original resource options, and records the SHA-256 and Git blob hash of each generated file. It enforces the upstream 524,288-byte cap independently for each artifact. The only catalogue text transform replaces the 19 family-name strings with equal character-list constructions.

Before relying on an old receipt, compare the current file hashes with `submission/assembly-manifest.json`, every module digest in that manifest, and the receipt's own input digest. Changing proof representation or an index argument invalidates a receipt for the previous bytes even when the mathematical proposition is unchanged.

The current assembler also applies `set_option maxHeartbeats 2000000 in` only to the unchanged `worldMeshes` declaration. The earlier complete assembly reached Lean's default 200,000-heartbeat limit while elaborating this 2,502-vertex literal. That incomplete declaration caused later finite-decision errors. The exact first error, the rejected input digest, and the successful targeted repair check are preserved in [official/attempt3](official/attempt3). The repaired proof differs by exactly that 36-byte option line. Its digest is `36a3eff60fc36f342ef154f7f323c14f40eb651bd50d66d5273593fc6b394c50`; its new whole-proof verdict is [accepted](official/attempt4/proofs.verdict.json). The run exited 0 after 1,260.39 seconds, with exactly `propext`, `Classical.choice` and `Quot.sound` in the final solution's axiom report.

## Component checks

`lean/run_lean.py` uses the caller's pinned `OMA_FC`, `LEAN`, `PERKEL_BUILD` and `PERKEL_LEAN_LOCK`. It puts the component build directory and the pinned dependency libraries on `LEAN_PATH`, and holds an exclusive lock for each compiler invocation. Keep generated `.olean` files outside the research source directory. One runtime owner must perform dependent checks sequentially.

The assembly order is GoldenCertificate, ConvexCertificate, PolytopeCertificate, RawData, ModelCertificate, ProjectionsData, ProjectionCertificate, ProjectionChecks, IncidentCertificate, IncidentChecks, SourceChecks and FinalCertificate. In the component directory, an individual check is:

```sh
python3 run_lean.py -o "$PERKEL_BUILD/ProjectionChecks.olean" ProjectionChecks.lean
```

Research probes can impose additional time and memory caps or vary elaboration scheduling to diagnose a bottleneck. Their exact arguments, process exits, budget-stop flags and resource measurements belong in the receipts. Such probes do not replace the official default check of the assembled pair.

## Official paired check

Use an isolated checkout of the pinned official repository and its pinned Formal Conjectures project. Verify that the exact target is still absent or reconcile its current canonical definition before staging the two candidate files. The staged statement is a proposed source translation, not a claim that it has been registered upstream. Keep every checker script unchanged. Both files must pass `tools/lint.py` against `data/catalog.json`.

With the two candidate files staged at `statements/mse-69180.lean` and `proofs/mse-69180.lean`, `OMA_FC` and `ELAN_HOME` set to the pinned installations, and absolute verdict destinations already prepared, run the unmodified checks sequentially under the shared lock:

```sh
flock --exclusive "$PERKEL_LEAN_LOCK" bash tools/check.sh statements/mse-69180.lean "$PERKEL_PACKET/verification/official/statements.verdict.json"
flock --exclusive "$PERKEL_LEAN_LOCK" bash tools/check.sh proofs/mse-69180.lean "$PERKEL_PACKET/verification/official/proofs.verdict.json"
```

The official script allows 1,200 seconds for the required import build and 1,800 seconds for the submission itself. Its batch harness separately imposes a 6 GiB memory cap. Preserve the process exit, raw output, exact inputs and returned verdict. For a positive proof, the completed statement guard and final axiom report must accept only `propext`, `Classical.choice` and `Quot.sound`. The statement's one expected registration placeholder is not permitted as a dependency of the proof's solution.

## Publication and credit

AlexxRussell's earlier statement/proof pair has filing priority: [submission 3d9e2b1472b5d5d9ed2d132e](https://lefttosolve.com/api/submissions/3d9e2b1472b5d5d9ed2d132e), receipts 13068 and 13067. This continuation has created no competing submission. A successful local checker run does not release that hold. Reconcile the earlier filing's actual disposition and exact canonical files before publishing or preparing a ready intake record.

Preserve W06's construction authorship, independent review, source geometry limitations and the observed status of the historical prize. A research checkpoint, a local accepted verdict and an internal `math-work` merge are intermediate states. Record upstream completion only from the actual canonical merge and matching proof/statement bytes, with the correct contributor attribution.
