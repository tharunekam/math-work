# Unchanged frozen request schema

The successor calls the existing frozen verifier validator; no trusted schema or checker implementation is changed. The request has exactly these fields: schema_version, request_id, purpose, target_id, source_repository, source_commit, proof_path, proof_sha256, proof_git_blob, checker_repository, checker_commit, formal_conjectures_repository, formal_conjectures_commit, mathlib_commit, lean_toolchain. Schema version is 1. Existing duplicate-key, byte-limit, value-type, format, repository, and fixed-pin checks remain in force.

The additional owner adapter restriction is a constant allowlist containing only oeis-a352632.R1.H1 and oeis-a343411.R1.H1. Its proof path must equal proofs/<exact target>.lean. Each ID selects one literal reduction path and expected Git blob; callers cannot provide or override these bindings. The prepare phase verifies that exact reduction blob at the unchanged checker commit.

The filled request selects A352632 at proof-source commit S=d98a7773040110c6919231dd0a0d5f8b86dfcd6a, with the independently reviewed SHA-256 c601888ba2ab0c390f4d023c885794ffaeda629ca6eeae4a1d26f046b5d0c258 and Git blob 93cbf7a9a8f14fc1a6b31c00e1259b0473c910de. Workflow W is the separate upcoming owned-worker commit. A343411 has no request or acceptance claim in this package.

## Exact operational delta

- One fixed target becomes a two-entry literal target-to-reduction path/blob map.
- Both validate and prepare enforce the computed canonical proof path.
- Validation evidence also records the selected reduction path alongside its existing blob field.
- Workflow/driver/request paths use the single finite-verifier directory; workflow and artifact names use w08-finite.

All other verifier loading, source S versus workflow W binding, push checks, credential isolation, fixed checker/runtime/dependency setup, shared math-fleet-verify queue, compilation delegation, finalization, axiom audit, upload, and acceptance gates are unchanged. EXACT_DELTA.patch shows the complete code/workflow change. Historical A343387 files are untouched.

## Owner publication destinations

- verify_request.py → research/math-fleet/workers/w08/finite-verifier/verify_request.py
- request.json → research/math-fleet/workers/w08/finite-verifier/request.json
- math-fleet-w08-finite-verify.yml → .github/workflows/math-fleet-w08-finite-verify.yml

Publish only after the independent adapter review. Fresh exact-target ownership/admission remains the controller's responsibility. No runtime or test suite was invoked in this preparation.
