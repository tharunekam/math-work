# From packed clauses to the original checker

[Exact compiled file](ExactReaderPacked.lean) · [compiler, standalone kernel, and ten named axiom reports](receipt.json)

This extends the prior [case-zero calculation](../reader-zero/README.md) with four proved declarations. All ten named statements in this module pass the strict Lean 4.33.1 compiler and independent leanchecker. The exact source has 341,205 bytes, SHA256 e5d17f5b5c7b7887df57ecfe6d8ad021d5b71816e24217108fb5f31dd5e241f2. Compiler: 12.697 seconds, 674,700 KiB peak RSS; standalone kernel: 0.713 seconds, 478,484 KiB. Neither phase used the canonical Mathlib imports. No registered proof is credited.

## Proven bridge

For an arbitrary base array, n, reader f, and unit list us, the theorem `caseDB_packed_reader` proves the exact equality

```lean
(List.range n).map f = base.toList →
  readClause (caseDB base us) i = packedReader f n us i
```

It holds for every natural index, including appended units and out-of-bounds reads, and retains the original default clause. The proof uses the original list-array correspondence, append indexing and range lookup, without unfolding a large concrete database.

`zero_packed_values` checks all twelve concrete packed reads against the lookup table with the kernel. It uses only propext. The generic theorem, `zero_agreement_of_packed`, and `dispatch_zero_of_packed` use propext and Quot.sound. The last theorem is precisely:

```lean
(List.range 9538).map packedClause = selectedBase.toList → e107DispatchCase 0
```

The only remaining assumption in this component is the explicit concrete list equality. The original selectedBase, unit construction, split hints, resolution pivot, trace semantics and case dispatch are unchanged. No proof of any different replayer's soundness is being substituted.

## Authorship and assembly

The frozen ExactCore sources and every original contributor retain their attribution. The 38-bit data decoder and packedClause definition are copied from [session-b95b's checked-in AllBlocks source](https://github.com/tharunekam/math-work/blob/e7006ca0e1640177f3b53ee89b0d363a0f7726f1/verification/e107-reduced-9538/session-b95b/numeric/canonical-chunks-proposal/verified-probes/AllBlocks.lean), lines 182–203 and 256–260, in the same projection as our original Clause type.

At the 02:25:44 UTC shared checkpoint the other owner reported independent receipts for all 49 blocks, but the first join process terminated, without an unconditional joined theorem. Even a verified projection assembly must be integrated with matching definitions and private identities before it can discharge this equality. All four official numerical files and a clean upstream check remain separate gates.

## Reproduction

```sh
lean -j1 -s65536 -M1300 -DElab.async=false -DautoImplicit=false -DwarningAsError=true -o ExactReaderPacked.olean ExactReaderPacked.lean
LEAN_PATH=. leanchecker -v ExactReaderPacked
```

Use the exact pinned toolchain and compare source, binary, object and log hashes with receipt.json. The two earlier incident logs in the adjacent repair-v2 directory concern the unchanged four-range hosted run. They are not outcomes of this new proof.
