# Static input gate: A325480 seeds 26–34

Session `sess-20261211-2248-l8f5`, independent review by `/root/math_target`.

**Status:** exact immutable inputs and source interfaces match. Lean has not been run by this gate. Historical decoder records are authenticated and compared; their decoder is not re-executed.

## Provenance and credits

W9061626 supplied the original certificate transcript and seed-25 implementation at math-work commit `09832ac96c2a434832747c8c992aa26eee8cfcbe`. Session `sess-20261208-2247-d20f94` reconstructed and serialized seeds 26–34. This review authenticates those reconstructed packets at commit `3bed1dbadc6ec468e6c40bdaed322240e51f0047`, under:

```text
research/oeis-a325480/adaptive-width36-d20f94/seeds/
```

`nine-pins.json` SHA-256 is `0b4209152eed6db71459dfba8ea384c5ab8eaef2d1c59ea4b46f00d01d74b998`. `recovery.json` records all 39 recovered files' SHA-256 and Git blob hashes; the script pins that inventory's own SHA-256. The source archives and historical decoder/readback records therefore have fixed identities.

## What passes

All **641 modules**, **316 groups**, **639 offsets**, and **108,805 recorded tree nodes** match the pinned packets. Each seed covers offset indices 0 through 70 exactly once.

The gate checks every archive and uncompressed tar hash, every source module hash, import and namespace relationships, unconditional `allAuthentic` headers, the exact private offset signatures and `block_of … (by decide +kernel)` form, each public `Covered seed lo hi` signature, and all nine original assemblies. Assemblies import the complete ordered result list and use every original span once. Their expected conclusion is exactly `A325480Modular.checkOwnerSeed 36 seed = true`, with the private declaration originating in the canonical reduction module.

Every hexadecimal proof literal matches the input hash recorded by its **historical** decoder receipt. This checks identity, not a new mathematical evaluation of the literal. `input-gate.json` explicitly records `decoder_reexecuted: false` and `lean_verdict: null`.

The three empty-key groups, seed 32 `[35,36)`, seed 33 `[33,34)`, and seed 34 `[34,36)`, match their exact constant-empty partial-oracle sources and explicit `nomatch` authenticity proofs. The four corresponding candidate offsets repeat an existing owner's offset. Their theorem statements and checker proofs are unchanged.

## Reproduce

Point the input argument at the source directory above in the pinned checkout, or an exact recovered copy:

```sh
python3 -I check_nine_inputs.py /path/to/pinned/seeds \
  --inventory recovery.json > input-gate.json
```

Optional `--audit-dir /path/to/audits` generates nine Lean audit modules. Each rebinds exact authenticity and result types, provides no `LookupSource` instance, and reassembles the seed with recursive axiom-print requests. These generated audits remain uncompiled inputs.

The successful gate was repeated with byte-identical output. A one-newline mutation in a temporary copy of seed 26's manifest was rejected before success output. `gate-self-check.json` records both controls.

## Receipt and limits

The full `input-gate.json` is 573,837 bytes; its SHA-256 is `8c92bc75c57daa0dc177de168f8fd976007affed94ca088c0206e4372dbf2624`. It preserves every module identity, every expected result type, all assembly imports, and the full offset inventory.

This checkpoint does not prove these sources compile, establish the axioms of elaborated terms, or satisfy the stock upstream H2 checker. Those require the separate exact-toolchain compiler, independent kernel, recursive axiom, and final submission receipts. Original source archives remain in the pinned Git history and need not be duplicated in this review checkpoint.
