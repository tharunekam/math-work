# Row726 candidate packet

Session: `sess-20261214-0600-9a73`  
Claim: `h3_row726_ordinary16693_compact_9a73` at commit `1c7d5320e58b28e03e4db80deb68a2ffb5b50080`

**Status: UNCOMPILED_PROOF_CANDIDATE_PENDING_HOSTED_GATE.** The bounded native trace generated candidate data. It does not establish this row or the whole H3 obligation. No proof replay, hosted job, upstream submission, or remote write was performed while constructing this packet.

## Exact target

The target is packet row 726, ordinary table index 518, base 16693, search exponent 53, and cutoff exponent 45. The immutable source is `lemmas/E1052H3Ced9/remaining/CellOrdinary16693.lean` at commit `61fa3e91347285df3e135ed9ecc204f34b9a0f56`, Git blob `a3ef281d1ea60792df907bd80e79fbf09f0dfc25`, SHA256 `39caeea7050c2fb055eb770e6212bd61e5efa285929410ddf04915c4085c1056`. The owned copy is in `inputs/CellOrdinary16693.lean`.

The original certificate is retained literally. Its ASCII SHA256 is `6161f70f77ee3f481d80ec0969a431941c07f79552ebf9ab06118993d9691520`. The original mathematical definitions, filter, decoder, numeric prices, and guards remain unchanged. Original mathematical and certificate authorship remains with the sources recorded in PureNumericDefault and the ced9 header.

## Candidate layout

`Checkpoints.lean` contains the exact original constants and 28 frontier paths. The diagnostic consumed 861 original actions: 858 encoded actions followed by three implicit zero-code actions. Its final frontier is empty and its entire remaining code is zero. It continues after the encoded code reaches zero until the full pending frontier is empty.

There are 27 individual segment sources. Each proposes a kernel-decided full-frontier check and its residual-preservation theorem. The selected batches copy those declaration bodies byte for byte:

| Batch | Segment indices | Actions |
| --- | --- | --- |
| Batch000 | 000–007 | 0–256 |
| Batch001 | 008–015 | 256–512 |
| Batch002 | 016–023 | 512–768 |
| Batch003 | 024–026 | 768–861 |

The last segment has 29 actions, from 832 to 861. `Final.lean` imports the four batches and Checkpoints. The individual Segment modules are authenticated reference inputs and must not also be imported into the selected closure, because they declare the same names. The final chain uses all 27 transitions and preserves the verified symbolic endpoint helper. It retains all four original test guards and unfolds only the cutoff, root, and initial-code aliases during final transport.

`FinalAudit7269a73.lean` copies the position, Boolean test, and search-closure theorem types directly from the original header. `FullNamedAudit7269a73.lean` requests all 68 named recursive axiom reports: 54 segment declarations, 11 final declarations, and three literal contracts. Allowed axioms are subsets of `propext`, `Classical.choice`, and `Quot.sound`.

The selected source closure has 12 modules and 404535 UTF8 bytes, including all four original/generic dependencies. The authoritative order and all SHA256/Git-blob pins are in `source-packet.json`. Both audit sources must be staged under their simple top-level module names, as specified by `stage_path`; their repository directories contain hyphens and are not their Lean module roots.

The numeric dependency is the existing exact byte copy at `verification/erdos1052/session-9a73/row692/inputs/PureNumericDefault.lean`, SHA256 `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c`, Git blob `900aa63f3c5c4f730f6bd0cf57e7bcab624fd965`. Stage it as top-level `PureNumericDefault.lean`. The remaining generic dependencies are Composition, Adapter, and Frontier at their original module paths. All source and local object hashes were unchanged before and after the diagnostic.

## Diagnostic evidence and limits

The actual commands and complete streams are in `diagnostics/`. The generator compilation passed in 1.533994166 seconds with wait4 peak 515884 KiB. The trace passed in 0.708606791 seconds with wait4 peak 491644 KiB. Both actual commands used `-j1 -M2200` and a 300-second command budget. Local RSS acceptance is a mandatory post-exit wait4 peak check; it is not a sampled aggregate process-group memory limit. Diagnostic source/object execution is untrusted data generation and cannot substitute for proof checking.

`generator/generate_proofs.py` is the parameterized emitter copied byte for byte from the accepted row707 preparation. `inputs/emitter-provenance.json` records that provenance. `generator/review_candidate.py` performs source identity, full remaining-code, path, batch multiplicity, exact contract, source graph, forbidden-construct, and diagnostic receipt checks. Its 528 checks passed; `candidate-review.json` is the measured static review. It did not compile any generated proof theorem or run a native proof replay.

The immutable historical monolithic attempt failed with kernel excessive-memory detection after 55.833552 seconds. Its external timeout and memory flags were false. The present packet changes proof decomposition while retaining the exact original target and definitions.

`phase1-audit.json` preserves the fresh read-only ownership and PR snapshot used before the parent claimed this scope. Its earlier snapshot and subsequent claim are labeled separately; historical records were not rewritten as current observations.

## Remaining acceptance gate

Fresh source-only staging must compile every selected module using the exact Lean 4.33.1 toolchain, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, then independently replay each native kernel check. The literal audits and all 68 exact named reports must actually pass. Source identities, allowed axioms, resource limits, complete stdout/stderr, and run provenance must be authenticated before marking row 726 proved. The source manifest keeps both `original_row_726_proved` and `whole_H3_proved` false.

`packet-files.json` freezes every local packet file except itself with byte count, SHA256, and Git-blob identity. No diagnostic `.olean` object is included in the publishable packet. Hosted-gate preparation is deferred until the root supplies the immutable source checkpoint.
