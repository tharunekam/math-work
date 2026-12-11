# Authenticated E107 support-146 component

Session `sess-20261211-2011-da78` reconciled the completed support-146 run on 2026-12-11. The mathematical proof remains credited to `sess-20261210-0037-a639`, with the original W9061580, W9061629, b95b, and 92ea foundations and credits preserved. This directory changes no proof source and records no new Lean run or upstream submission.

The original [run 48468653106](https://github.com/tharunekam/math-work/actions/runs/48468653106), [job 148887013322](https://github.com/tharunekam/math-work/actions/runs/48468653106/job/148887013322), and [artifact 16364587494](https://github.com/tharunekam/math-work/actions/runs/48468653106/artifacts/16364587494) completed successfully on 2026-12-10. The ledger had still described the exact 146-case component as awaiting its verdict.

## Exact proved statement

`E107SupportShortA639.refuted`, checked through the independent literal `E107SupportShortA639Contract.refuted`, proves

```lean
∀ i ∈ (L : List Nat), E107Copy91.Refuted i
```

Here `L` is the exact list of 146 distinct indices in [the original contract](original/project/E107SupportShortA639Contract.lean), [receipt](original/receipt.json), and [coverage record](coverage.json). The definition in the original `CopyCore.lean` is

```lean
def Refuted (i : Nat) : Prop := ∀ (v : Nat → Bool),
    ¬ Fleet107.Valid v (OMA.E107TraceSolver.caseDB selectedBase (unitsAt i))
```

`selectedBase` is the original `OMA.E107CompactProof.selectedBase`, and `unitsAt` is the original per-case lookup. The original source module is preserved byte-for-byte inside the ZIP. No predicate or signature was weakened.

## Provenance and authenticated evidence

| Binding | Value |
| --- | --- |
| Run commit | `4eca5346740dd42a7ad3c41deeeea9a2f24c42f5` |
| Run tree | `d6420e5deebde0a325d55e28dc6fd4abba2c8bd3` |
| Source checkpoint | `49de4585bfffd03b6520443652d4edea02e9cf0f` |
| Foundation checkpoint | `ddec13d33805301c9c8eb07ee3b8b56e9f60dc1f` |
| Original artifact bytes | 2,477,079 |
| Original artifact SHA256 | `6586033917d3ce32b85c2806336a1e160bff65ed7b51433691692fbaf76905d7` |
| Receipt SHA256 | `eec5c2d91b7d4fd6d2fe57bfc3b9d1c568df162feac55d159767c57022d7e116` |
| Exact decoded job-log bytes | 195,714 |
| Job-log SHA256 | `80a73505cc2c568262818844b9b322e1e4cda1a54d8f2e830c1c8b99fdd15bfe` |
| Contract source SHA256 | `bfb94f6249b9af844c72ac65b732c0ac9789d4de65196bcf1c92d25312c795f3` |

The [original ZIP](artifact-original.zip) preserves all 361 original members: all 56 pinned input sources, the generated contract and audit sources, all 58 compiled objects, all command streams, the runner, request, receipt, version and binary records, and the original member checksum file. Its expanded content is 8,563,301 bytes. Selected originals are also extracted under `original/` for convenient review; their bytes match the ZIP members.

The [authentication report](authentication.json) independently binds every input source's bytes, SHA256, and Git blob to the immutable run tree. It also binds the request and runner Git blobs, verifies all 360 member checksum entries, all 58 compiled-object hashes, and all 238 command-stream hashes. The GitHub [run/job/artifact metadata](github-provenance.json) corroborates the run commit and original artifact digest. The raw [job log](job-original.log) contains compressed copies of the receipt, request, Lean version, and toolchain check; all four decode byte-identically to the ZIP members. The archived log is the exact UTF-8 encoding of the connector's decoded log string; no newline normalization was used.

All 119 original commands exited zero with empty stderr. The original 58 compilations produced exactly the expected 60 informational reports, and all 54 prerequisite kernel replay markers match. The final command was:

```text
leanchecker --fresh --verbose E107SupportShortA639Contract
```

It exited zero after 87.008 seconds. Its [stdout](original/streams/complete-fresh-kernel.stdout) is the 52-byte marker `replaying E107SupportShortA639Contract with --fresh`, not a declaration-by-declaration transcript. The archived runner creates a fresh project directory, validates the source bindings and import closure, rejects failed commands or stderr, compares the exact aggregate and independent contract types, and marks acceptance only after fresh replay and post-replay hashes.

| Declaration | Original reported axioms |
| --- | --- |
| `E107SupportA639.finalize` | `propext`, `Quot.sound` |
| `E107SupportA639.lift` | `propext`, `Quot.sound` |
| `E107SupportShortA639.refuted` | `propext`, `Classical.choice`, `Quot.sound` |
| `E107SupportShortA639Contract.refuted` | `propext`, `Classical.choice`, `Quot.sound` |

An additional [independent review](INDEPENDENT_REVIEW.md) checked the artifact, raw logs, source safety, exact statement, and axiom reports without executing Lean. To reproduce the deterministic archive authentication from a clone containing the immutable run commit:

```sh
python -I verification/e107-reduced-9538/session-da78/support146-reconciliation/authenticate.py --repo .
```

This command performs byte, metadata, Git-tree, and receipt checks only. It does not run the archived runner or any Lean binary. Its JSON output should match `authentication.json`.

## Remaining obligations

The newly authenticated 146 cases overlap the prior 33 direct proofs at exactly indices 60, 63, and 905. Together with those prior proofs, the accepted proof of index 373, and the accepted mask proofs of 13, 21, 22, 25, and 26, the ledger now has **182 distinct direct semantic refutations**. The exact union and complement are recorded in [coverage.json](coverage.json).

The remaining **808 direct semantic cases** are only generated source in 38 disjoint batches. The archived [generation manifest](original/batches-generation-manifest.json), Git blob `edfe776c768fe06f5abe3e0dd3cd1b49a8f34c39` at checkpoint `1a9302831bdd0751855790da1c79773ea2ba0b51`, is a coverage plan, not a successful Lean receipt. This reconciliation claims none of those batches. Their kernel verification and the complete semantic assembly remain open.

The final native pull observed concurrent claim commit `2c5ca191a5326ece13f334c262bce79f8d816863` by `sess-20261211-2010-3823`. That session owns verification of the 38 unchanged residual modules and a separate semantic adapter; it explicitly preserves this support-146 reconciliation. Both complete ledger sections were retained during the append-only rebase conflict. Future work must respect that active verification ownership and a639's source authorship.

Separately, the original Boolean dispatch has **143 proved evaluations and 847 outstanding fallback evaluations**. Direct semantic results do not prove additional evaluations of that Boolean search. The full registered H2 still requires a complete, size-compliant proof and acceptance of its exact submitted bytes by the unchanged canonical checker. The receipt explicitly records `registered_problem_solved=false`, `official_checker_run=false`, and `external_verifier=false`. The original a639 broader support scope and every other owner's scope remain untouched.
