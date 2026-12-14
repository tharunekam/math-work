# Exact numeric packing verification

Session: `sess-20261214-0606-b3e8`.

This isolated gate verifies the exact natural-number certificate representation. It supplies no concrete row closures, declares no `OMA.solution`, and does not claim a complete H3 proof.

The frozen original `PureNumericDefault.lean` is byte-bound to Git blob `900aa63f3c5c4f730f6bd0cf57e7bcab624fd965`. The helper and all 922 scalar proofs are preserved byte-for-byte from the independently kernel-checked local milestone `17799165d5652def594b3a323ec3baeb49a32f50`.

## Representation and original targets

The decoder uses only Nat arithmetic and structural recursion. Its 512 dictionary entries each pack a hexadecimal fragment of at most eight digits plus its length into 36 bits. The certificate consists of 9-bit token identifiers and a leading sentinel. The source audit reconstructs every dictionary entry, checks token framing and sufficient structural fuel, and independently decodes every expression to the exact corresponding original literal.

All 24 original table names, order, partitions, and 922 values are preserved. New table identities are assembled from every scalar equality using a small private equality-induction congruence proof. The generator independently reconstructs those table definitions and proof terms from the reviewed scalar sources and original core.

The type-guard module has 922 exact scalar checks, 24 exact table checks, and 24 rewrites through the unchanged `WitegNumericInstructions.verify` function for arbitrary mode and row list. These rewrites assert equality of checker results; they do not assert that any checker returns true.

The expression-plus-decoder-body representation saves 18,076 bytes against the original literals. This accounting includes the 4,886-byte decoder body. A complete single-file assembly requires its own source-size and compilation check.

## Hosted gates

Only this workflow and its exact driver, manifest, and five source paths trigger `.github/workflows/e1052-numeric-packing-b3e8.yml`. The workflow uses read-only contents permissions, pinned actions, the exact event commit, and a fresh official Lean 4.33.1 archive bound by SHA256 and byte count.

The original core, decoder, scalar contracts, table definitions, table contracts, and generated type guard each require a fresh strict compile and a separate kernel replay. Each real command has a 600-second bound. Compiles use `--trust=0 -j1 -DElab.async=false -DwarningAsError=true -M3500`; kernel replays use `leanchecker -v`. All 12 stages must pass.

All 922 scalar axiom reports and both sets of 24 table reports are checked at their exact source positions and names. All 970 reports must be empty. The unqualified scalar audit commands remain unchanged from the locally verified source; the checker resolves only their exact reviewed namespace and fixed three-digit indices.

The runner preserves actual subprocess exits, timeout/spawn failures, raw stdout/stderr, resource receipts, source and executable hashes, and incremental object hashes. Its RUSAGE_CHILDREN maximum is explicitly labeled cumulative within the driver process, not a per-command peak.

## Evidence and status

All full sources, objects, and actual receipts are uploaded as artifacts. Selected exact text is also transported in numbered 200,000-byte ASCII chunks with per-file, per-chunk, and whole-envelope hashes. The markers are `H3_PACKING_EVIDENCE_INDEX_JSON=` and `H3_PACKING_EVIDENCE_CHUNK_JSON=`. No recorded stream is omitted; JSON record size is bounded to 1 MB and the total envelope to 16 MB.

Only a successful hosted run can write `EXACT_NUMERIC_PACKING_VALUES_VERIFIED`. Source-only preflight has passed for all five source bindings, independent table/proof regeneration, and the 427,748-byte generated type guard. The new exact-position audit parser was independently exercised on all 922 actual local compiler reports. A 1,085,663-byte source-only transport fixture recovered all copied raw streams and the nested type guard from six chunks. None of these preparation checks is a new Lean verdict.
