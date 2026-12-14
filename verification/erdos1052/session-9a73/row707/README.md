# Row707 candidate packet

Session: `sess-20261214-0600-9a73`  
Claim: `h3_row707_ordinary14489_compact_9a73` at commit `b3f0cd3a0c192c8fe7a1d902c0a0834dd5373090`

**Status: UNCOMPILED_PROOF_CANDIDATE_PENDING_HOSTED_GATE.** The bounded native trace generated candidate data. It does not establish this row or the whole H3 obligation. No hosted job, upstream submission, or remote write was performed while constructing this packet.

## Exact target

The target is packet row 707, ordinary table index 431, base 14489, search exponent 53, and cutoff exponent 57. The immutable source is `lemmas/E1052H3Ced9/remaining/CellOrdinary14489.lean` at commit `61fa3e91347285df3e135ed9ecc204f34b9a0f56`, Git blob `aeb522badf430856a0993408f8f31cedc01238c7`, SHA256 `009b04dfdb8cb0d156cc17874c99e6bdfb6f4bbf579f3e09adb5bac723326eb9`. The owned copy is in `inputs/CellOrdinary14489.lean`.

The original certificate is retained literally. Its ASCII SHA256 is `4c68700b7532307001534324ec6667ca49ac586e366380d565032e6e8ff5bd36`. The original mathematical definitions, filter, decoder, numeric prices, and guards remain unchanged. Original mathematical and certificate authorship remains with the sources recorded in PureNumericDefault and the ced9 header.

## Candidate layout

`Checkpoints.lean` contains the exact original constants and 27 frontier paths. The diagnostic consumed 813 original actions: 806 encoded actions followed by seven implicit zero-code actions. Its final frontier is empty and its entire remaining code is zero. It did not stop merely when the encoded code reached zero.

There are 26 individual segment sources. Each proposes a kernel-decided full-frontier check and its residual-preservation theorem. The selected batches copy those declaration bodies byte for byte:

| Batch | Segment indices | Actions |
| --- | --- | --- |
| Batch000 | 000–007 | 0–256 |
| Batch001 | 008–015 | 256–512 |
| Batch002 | 016–023 | 512–768 |
| Batch003 | 024–025 | 768–813 |

`Final.lean` imports the four batches and Checkpoints. The individual Segment modules are authenticated reference inputs and must not also be imported into the selected closure, because they declare the same names. The final chain uses all 26 transitions and preserves the verified symbolic endpoint helper. It retains all four original test guards and unfolds only the cutoff, root, and initial-code aliases during final transport.

`FinalAudit7079a73.lean` copies the position, Boolean test, and search-closure theorem types directly from the original header. `FullNamedAudit7079a73.lean` requests all 66 named recursive axiom reports: 52 segment declarations, 11 final declarations, and three literal contracts. Allowed axioms are subsets of `propext`, `Classical.choice`, and `Quot.sound`.

The selected source closure has 12 modules and 403587 UTF8 bytes, including all four original/generic dependencies. The authoritative order and all SHA256/Git-blob pins are in `source-packet.json`. Both audit sources must be staged under their simple top-level module names, as specified by `stage_path`; their repository directories contain hyphens and are not their Lean module roots.

The numeric dependency is the existing exact byte copy at `verification/erdos1052/session-9a73/row692/inputs/PureNumericDefault.lean`, SHA256 `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c`, Git blob `900aa63f3c5c4f730f6bd0cf57e7bcab624fd965`. Stage it as top-level `PureNumericDefault.lean`. The remaining generic dependencies are Composition, Adapter, and Frontier at their original module paths. All source and local object hashes were unchanged before and after the diagnostic.

## Diagnostic evidence and limits

The actual commands and complete streams are in `diagnostics/`. The generator compilation passed in 0.913402952 seconds with wait4 peak 517460 KiB. The trace passed in 0.966467631 seconds with wait4 peak 491604 KiB. Both actual commands used `-j1 -M2200` and a 300-second command budget. Local RSS acceptance is a mandatory post-exit wait4 peak check; it is not a sampled aggregate process-group memory limit. Diagnostic source/object execution is untrusted data generation and cannot substitute for proof checking.

`generator/generate_proofs.py` is the parameterized emitter copied byte for byte from the row711 preparation. `inputs/emitter-provenance.json` records that provenance. `generator/review_candidate.py` performs source identity, full remaining-code, path, batch multiplicity, exact contract, source graph, forbidden-construct, and diagnostic receipt checks. Its 513 checks passed; `candidate-review.json` is the measured static review. It did not compile any generated proof theorem or run a native proof replay.

The immutable historical monolithic attempt failed with kernel excessive-memory detection. The present packet changes proof decomposition while retaining the exact original target and definitions.

## Remaining acceptance gate

Fresh source-only staging must compile every selected module using the exact Lean 4.33.1 toolchain, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, then independently replay each native kernel check. The literal audits and all 66 exact named reports must actually pass. Source identities, allowed axioms, resource limits, complete stdout/stderr, and run provenance must be authenticated before marking row 707 proved. The source manifest keeps both `original_row_707_proved` and `whole_H3_proved` false.

`packet-files.json` freezes every local packet file except itself with byte count, SHA256, and Git-blob identity. No diagnostic `.olean` object is included in the publishable packet.
