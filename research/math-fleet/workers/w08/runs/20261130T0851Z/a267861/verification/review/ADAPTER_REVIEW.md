# A267861 verification extension: independent static review

**PASS.** All three extensions make only the intended exact A267861 H1 allowlist addition. Two diagnostic strings change from “two-entry”/“two-target” to “target.” No other executable code changed.

I checked every byte against the actual-reviewed baseline, reconstructed each baseline by removing its one mapping entry and reversing only those diagnostic edits, and obtained byte-for-byte equality. The supplied `EXACT_DELTA.patch` equals the entire independently generated diff. Python syntax and all declared file lengths, SHA-256 values and Git blobs agree with `ADAPTER_BINDINGS.json`; no code was executed.

| File | Reviewed SHA-256 | Baseline SHA-256 |
|---|---|---|
| `verify_request.py` | `776a479bf58b235f2a89d1c0c6e057d0fa473b6875bfd05456f881f79b01b45b` | `71b2ea5ac0b61b06515ab21466a3fb3e3e071aebfa43b6e948a26273bff7165c` |
| `verify_artifact.py` | `0120e8ee30b04b57803fc8b879f28c494fa98be113ca7456e4a94ba85ca3f090` | `fab8f2b5f78180c4a677bb427ed5df8ac62522b96af8d0e26cedf89f57619857` |
| `verify_pr_artifact.py` | `79679970e2244398902322997222816e3df13a278cf740743b5e128a630f72ff` | `3bee59d9b39c7f38f3b3a89578af16652d7a1dabde90e9f7aa64e87e7d6c2067` |

## Exact target mapping

- Target: `oeis-a267861.R1.H1`.
- Prerequisite: `reductions/oeis-a267861.R1.lean`, Git blob `4d38beda0ec0541fc844319e9b2cdffd5c7787d3`.
- Target declaration: `OMA.R_oeis_a267861_R1.H1`; generated guard remains root-qualified.
- Import: `OMAReductions.R_oeis_a267861_R1`.
- Canonical proof path remains computed as `proofs/<exact-target>.lean`.

The literal cached reduction has the expected Git blob, namespace and H1 declaration. It is the finite 1..1000 obligation, with the separate H2 tail unchanged. This review does not reassess the controller's live admission or claim. Both existing A352632 and A343411 entries remain identical; no other target is admitted.

## Preserved verification boundary

The unchanged workflow has SHA-256 `ec6fd6ca5d344d16e2aecb962430d95bea53d403419e659ffb0d753e02c7ed90`. It retains the shared `math-fleet-verify` concurrency group, `queue: max`, no cancellation, read-only contents permission and disabled checkout credential persistence.

Because all nonmapping code is byte-identical, the frozen verifier/checker pins, source-S/workflow-W provenance, exact reduction/blob validation, nine dependency pins and Lean full commit, actual exit/guard/compiled-source/axiom checks, immutable archive parsing and atomic output claim are unchanged. The PR auditor retains its first-attempt restriction, successful actual gate requirements, authenticated checkout-log binding to the tested merge and source/base parents, and exact two-file verdict archive checks.

No source/request or other agent's files were edited. No helper execution, runtime or synthetic test, network call, kernel acceptance, or parent-closure claim occurred. The new exact source/request and real hosted run still require their normal separate checks.
