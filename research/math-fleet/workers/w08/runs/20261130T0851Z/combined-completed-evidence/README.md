# Three verified finite steps: combined evidence checkpoint

This checkpoint preserves the exact A401368 source package and the actual successful verification evidence for `oeis-a267861.R1.H1`, `oeis-a275656.R1.H1`, and `oeis-a401368.R1.H1`. Each result has a successful pinned official-checker verdict and a completed independent authenticated-artifact audit. Their exact proof source, separate workflow request, compiler/dependency pins, statement guard, four zero exit records, and permitted axiom closure are bound in the per-target receipts.

These are finite H1 leaves. Their H2 obligations and unbounded parents remain separate. Existing credits are preserved in the original source and review records. Official proof PR acceptance and merge are still pending for all three newly verified leaves.

## Scope of this checkpoint

The A401368 source package's 59 archive entries remain byte for byte unchanged. Its single stable worker-state entry is replaced with a current consolidated record: all three actual audits and independent reviews passed, the official checker accepted the exact proofs, and the PR/merge gates remain pending. A401368 remains the active target under the existing lease; the released A267861 and A275656 leases remain released. No CONTROL record or lease is changed by this local package.

The complete runtime archives are stored as text payloads plus RFC4648 `artifact.zip.base64`. Decoding each base64 file recovers the exact authenticated archive whose SHA-256 appears in its receipt. The original review Markdown/JSON, reviewed runtime auditor, and expected metadata are preserved without alteration. The separate reproducible A267861 independent checker and its original output are included as additional evidence.

The earlier A275656 pending/release receipt is preserved beneath its publication archive. The bounded runner-blockage investigation is stored under `runner-blockage-audit/`, including its exact source snapshots and historical queue observations. Its dated queue state is historical; the three proof workflows subsequently completed successfully. No runner or workflow was changed by this checkpoint.

## Publication boundary

The expected worker parent is W5 `bbc8e3dd6fee1943beafac7c012c5c3ab2849ab6`. Every path is beneath the worker's run directory except the one authorized `research/math-fleet/workers/w08/STATE.json` update. There are no stable driver, request, workflow, or canonical proof mutations and no new verification request.

`PUBLICATION_ALLOWLIST.json` records the UTF-8 byte count, Unicode code-point count, SHA-256 and Git blob identity of every included file except its own self-referential entry. Local `ASSEMBLY.json` binds the exact final content-entries JSON with both byte and character counts. `PACKAGE_BINDINGS.json` identifies the two unchanged component packages and the single explicit state replacement. The controller must confirm the current parent and new archive prefixes before the one-commit publication.

No compiler, independent artifact audit, or remote action was rerun during this assembly. The short runtime packager was inspected before execution; it reads existing evidence, checks its immutable bindings, encodes the existing ZIP files, and assembles text entries. This combined package performs only byte, path, provenance, and claim checks.
