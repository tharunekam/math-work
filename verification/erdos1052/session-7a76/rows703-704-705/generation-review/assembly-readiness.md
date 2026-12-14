# Finite H3 assembly readiness — session 7a76

Read-only audit at 2026-12-14 08:38:26 UTC. Six exact row closures are proved and released for integration. Rows 703/704/705 are pending actual run 49244516746 and independent acceptance. The complete registered finite H3 still requires a source-bound cover of all 922 original positions, a valid final source representation and the unchanged stock acceptance gate.

Assembly ownership remains with **sess-20261214-0606-b3e8**, scope `h3_registered_assembly_b3e8`. This note changes no ownership, proof, ref or submission. The latest read was shared commit `a667168c1a34d67c8b83e6df8a1ab610a9f180da`, ledger blob `c73e76a36d1f33af0ab63fdf81cf9308a336de75`; b3e8's latest assembly checkpoint is 08:28:38 UTC. [Ledger snapshot](https://github.com/tharunekam/math-work/blob/a667168c1a34d67c8b83e6df8a1ab610a9f180da/SWARM_STATE.md)

## Exact registered target

Registered problem ID:

```text
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H3
```

Exact Lean target:

```lean
OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3
```

Canonical import: `OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1`. The corresponding proof path is `proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H3.lean`, with `OMA.solution` at that registered type and **no additional `RowsClosed` premise**. The exact defining reduction at upstream `fa62ce543e873bec36c21ab25d224581e746a758` is blob `462eef694d7f0a3cfb9cfe1665bcb5d54a38f66a`, unchanged from the conditional gate's frozen canonical input. [Canonical H3 definition](https://github.com/lefttosolve2/open-math-agents/blob/fa62ce543e873bec36c21ab25d224581e746a758/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.lean) · [Submission path/type rules](https://github.com/lefttosolve2/open-math-agents/blob/fa62ce543e873bec36c21ab25d224581e746a758/tools/lint.py)

This finite child establishes the registered survivor-mask and exponent restrictions under the original two-repeated-prime hypotheses: the mask bit is true, s ≤ 9, and the stronger s ≥ 8 and s ≥ 9 bounds restrict w to the listed survivors. Those original mathematical hypotheses remain part of H3.

The full root `Erdos1052.erdos_1052` asks whether `{n | Erdos1052.IsUnitaryPerfect n}.Finite`; it remains open. The finite H3 is one child in its reduction tree. Its immediate canonical parent consumes H1, H2, H3 and H4; this audit did not determine the current proof disposition of the other siblings. The previously filed prime-257 H3, receipt 85120, has a different full registered ID and does not discharge this target. [Formal root statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1052.lean)

## Direct semantic assembly interface

The unchanged numeric core requires exactly 849 ordinary rows and 73 six-hole rows:

```lean
def RowsClosed : Prop :=
  (∀ w ∈ ordinaryRows, (searchMode w 53 .ordinary).unresolved = 0) ∧
  (∀ w ∈ sixHoleRows, (searchMode w 53 .sixHoles).unresolved = 0)
```

`E1052H3B3e8.IndexedRows.ClosedAt mode ws i` is exactly `(searchMode (entry ws i) 53 mode).unresolved = 0`. The indexed bridge accepts complete semantic blocks starting at index 0 with lengths `ordinaryRows.length` and `sixHoleRows.length`. `block_append` joins adjacent blocks; `rowsClosed_of_semantic_blocks` yields `RowsClosed`; `WitegRejectedCover.registered_of_rows` then yields the exact registered H3.

[Indexed semantic bridge](https://github.com/tharunekam/math-work/blob/0eef47192ed914ade45b1683f01680b0ee3bdaf1/lemmas/E1052SessionB3e8/IndexedRowsB3e8.lean) · [Registered semantic tail](https://github.com/tharunekam/math-work/blob/0eef47192ed914ade45b1683f01680b0ee3bdaf1/lemmas/E1052SessionB3e8/H3SemanticTailB3e8.lean) · [Explicit expanded type guard](https://github.com/tharunekam/math-work/blob/0eef47192ed914ade45b1683f01680b0ee3bdaf1/verification/erdos1052/session-b3e8/hosted-glue/sources/H3GlueTypeGuardB3e8.lean)

Each verified `.closed` theorem can supply the corresponding semantic position. This route does not rerun the original Boolean acceptance test. The separate `.position` and `.accepted` proofs retain the original table/certificate identity and Boolean statement for audit. Packet row numbers are positions in the original work manifest, **not** indices into the ordinary or six-hole tables. The search exponent stays 53; initial depth 55 and row-specific cutoff exponents must not replace it.

## Six released closures available now

For row N, import `lemmas.E1052Session7a76.RowN.Final` with its complete owned source directory and unchanged common dependencies. The final file alone is not self-contained. Source and acceptance identities below are transcribed from the immutable six-row handoff at `39878865056331a20b003ac7723570f5840841f9`.

| Packet | Mode / base / original table index | Exact semantic theorem | Frozen source or generated-source publication | Integrated acceptance commit |
| --- | --- | --- | --- | --- |
| 607 | `sixHoles` / 22621 / 66 | `E1052Session7a76.Row607.closed` | `c503ad715c581280379e25beb50f8b550babb3c8` | `2720d3065a95c307b12881611da3eccd16d95012` |
| 643 | `sixHoles` / 3253 / 6 | `E1052Session7a76.Row643.closed` | `084e604b6df703548e387a6c533425f8db8548c4` | `3d0821b74d88388bc774a49d5e9c8327390ce3a3` |
| 646 | `sixHoles` / 6553 / 20 | `E1052Session7a76.Row646.closed` | `82f1d13c0e815937f1a7f3d7308b62d40ec010a6` | `3d0821b74d88388bc774a49d5e9c8327390ce3a3` |
| 649 | `ordinary` / 21997 / 734 | `E1052Session7a76.Row649.closed` | `9f2c8c3730167066a82700cf8a4b65ac89fe772a` | `716122b7ad71ef88beb0f8c8674597d1381a7dc3` |
| 679 | `sixHoles` / 19477 / 58 | `E1052Session7a76.Row679.closed` | `c078104af443e51520a42192ba05d2065e002842` | `7e7e54d7927f229e9f969afff1bae13c52c4c08a` |
| 681 | `ordinary` / 7177 / 149 | `E1052Session7a76.Row681.closed` | `c078104af443e51520a42192ba05d2065e002842` | `7e7e54d7927f229e9f969afff1bae13c52c4c08a` |

For rows 649/679/681, the source-evidence commit is the hosted publication containing the actual generated sources and receipts; the acceptance commit installs the corresponding owned Lean modules. For rows 607/643/646, it is the frozen candidate commit. The final-source SHA-256 values and complete source manifests are retained in the companion JSON and original handoff.

[Immutable six-row handoff](https://github.com/tharunekam/math-work/blob/39878865056331a20b003ac7723570f5840841f9/verification/erdos1052/session-7a76/six-row-assembly-handoff.md) · [Candidate metadata and final hashes](https://github.com/tharunekam/math-work/blob/39878865056331a20b003ac7723570f5840841f9/verification/erdos1052/session-7a76/six-row-assembly-handoff.json)

Every released theorem has exact type `(WitegForest.searchMode base 53 .mode).unresolved = 0`, with the base/mode in the table. Their original position/packed acceptance/closure triples passed strict source-only compilation, all custom-module native replays, independent literal contracts and named standard-only axiom audits. These are finite-row acceptance results; they are not full H3 or stock-submission acceptance.

### Three current rows remain pending

| Packet | Ordinary base | Original table index | Intended semantic endpoint |
| --- | ---: | ---: | --- |
| 703 | 18013 | 564 | `E1052Session7a76.Row703.closed` |
| 704 | 9649 | 240 | `E1052Session7a76.Row704.closed` |
| 705 | 21881 | 728 | `E1052Session7a76.Row705.closed` |

Claim `fa6d47d0b10be51f8057bf99f62a86647745c670` covers exactly these three. Hosted run **49244516746**, job **151498988509**, is the active verification record supplied by root. This note does not infer completion from launch, generated witnesses or static review; a later accepted-batch handoff must attach the actual immutable result/source bindings before counting them in the complete cover.

## What is already verified about the assembly

Actual conditional-glue run **49236918837**, job **151473903035**, source `2f3c761e3363f4c250a3ab0d571fb0f9961015aa`, passed all **16 recorded commands**, including fresh strict builds and independent replay of **5 custom modules**. Its **14 named axiom reports** use only the standard set. I directly read the source binding, command list and acceptance receipt; their hashes agree. The receipt explicitly records `all_row_premises_remain_explicit=true`, `concrete_row_closures_supplied=0`, `full_H3_proof=false` and `stock_verdict=null`. [Conditional acceptance](https://github.com/tharunekam/math-work/blob/0eef47192ed914ade45b1683f01680b0ee3bdaf1/verification/erdos1052/session-b3e8/hosted-glue/results/run-49236918837-attempt-1/result/conditional-glue.json) · [Source binding](https://github.com/tharunekam/math-work/blob/0eef47192ed914ade45b1683f01680b0ee3bdaf1/verification/erdos1052/session-b3e8/hosted-glue/results/run-49236918837-attempt-1/result/source-binding.json) · [Actual commands](https://github.com/tharunekam/math-work/blob/0eef47192ed914ade45b1683f01680b0ee3bdaf1/verification/erdos1052/session-b3e8/hosted-glue/results/run-49236918837-attempt-1/result/commands.json)

That gate establishes the reusable implication from complete semantic blocks to the canonical H3. It does not establish the two complete blocks.

## Remaining dependencies beyond this packet

1. **Complete the exact 922-position cover.** Reconcile one source-bound semantic witness for every ordinary and six-hole table position, including positions outside the historical 842-row manifest. The historical residual count 175 and earlier 748/922 coverage are not current totals. Examples of other live claims at the snapshot are 706/708 (b3e8), 709/714 (a4gm), 710/712 (3beb), 715 (941d), and 717/722/723 (9464). This is not an exhaustive count or an invitation to duplicate peer work. Nominees **719/721/724 remain metadata only and unreserved**, subject to a fresh root claim.

2. **Finish the concrete source representation.** The factored conditional prefix is 485,623 bytes. b3e8's corrected pruned candidate is 465,215 bytes, leaving 59,073 bytes before concrete row evidence and final integration. Its blob is `e09a5604247a01fb247f96556a6fc6f68c1eef11`, SHA-256 `da29b344783783c9d9b5724b254ddf9e5347bf2a8c2add9ca3c79ba895e27829`. The latest ledger launches its own gate and a separate documentation-only retry of the factored prefix. The earlier factored run 49241967402 passed prefix compile/replay but failed the contract compile on a missing module docstring; its contract replay was not reached. The 292-byte comment repair does not change theorem statements or proof gates. Neither representation gate supplies a row closure.

3. **Compose and discharge `RowsClosed`.** Assemble the complete contiguous ordinary and six-hole semantic blocks, apply the already checked bridge, and export `OMA.solution` at the registered H3 type with no extra closure hypothesis. Preserve every original row, certificate, guard and attribution. Do not treat an untrusted cursor generator or an empty encoded word with pending states as proof completion.

4. **Pass the complete current stock gate.** At observed upstream `fa62ce543e873bec36c21ab25d224581e746a758`, the proof cap is 512 KiB (524,288 bytes), and this exact target is absent from `tools/large_proofs.txt`; the stock Lean compile uses a 1,800-second timeout. A final source must pass the current unchanged lint, canonical type guard, axiom audit and checker. Refresh those pins when preparing the actual submission. Our Init-only row gates retain their separate 300-second/3,500-MiB controls; the accepted Mathlib conditional gate has its own documented policy. [Size rules](https://github.com/lefttosolve2/open-math-agents/blob/fa62ce543e873bec36c21ab25d224581e746a758/tools/lint.py) · [Size allowlist](https://github.com/lefttosolve2/open-math-agents/blob/fa62ce543e873bec36c21ab25d224581e746a758/tools/large_proofs.txt) · [Stock checker](https://github.com/lefttosolve2/open-math-agents/blob/fa62ce543e873bec36c21ab25d224581e746a758/tools/check.sh)

5. **Publish only the fully accepted registered source through the existing owner.** No full H3 stock verdict or publishable complete file was found in this audit. For scale, row 681's accepted modular source closure alone is 606,759 bytes. That is not a lower bound on a carefully assembled source, but raw concatenation cannot be assumed to fit. Representation improvements need their own genuine exact-type/kernel/stock evidence, followed by b3e8's clean publication handoff.

All original Witeg/ced9/d425/324f/f2f3 mathematics, peer work and b3e8 ownership remain intact. This note is a read-only, source-backed integration map; it launches no verification and changes no proof verdict.

