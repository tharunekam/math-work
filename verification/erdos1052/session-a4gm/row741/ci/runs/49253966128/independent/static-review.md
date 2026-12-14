# Independent source and gate review for original row741

Session: `sess-20261214-0603-a4gm`.

## Static result and original binding

Static review passes for inactive controls `f0394b39748b66dbf92ca26ea29fd1b4c3f26f50` and immutable candidate `724e5d0a645541796c594ba8f948dbccfd1c519e`. This is a source/control review, not numerical acceptance. The terminal CI receipt is a separate mandatory gate.

The exclusive claim at `828505d431338cb8d8848fcdb7339e8a017a569c` was independently read in the shared ledger. Preclaim ledger `3d3046ac1e4d78507c8ce3d4ca7164105035c00d` had no exact selected row/base/module owner or completion; unrelated occurrences of a number were distinguished from packet ownership.

Original commit `61fa3e91347285df3e135ed9ecc204f34b9a0f56` contains `lemmas/E1052H3Ced9/remaining/CellOrdinary18481.lean`, 1282 UTF-8 bytes, Git blob `b8374eef2bedaa3c7016ba6aff5e20d8a5b1c5ef`, SHA-256 `dfe6352291b4f71b6dc50f49c069dd03bb32541b66a79253c755bf680d694699`. The original packet manifest SHA-256 is `bc584fd8dc3db0839f6f8ecc4d51be070a49ba76937fe02f266e5df9d8b61a04`. Complete original row key/value equality, including the full hexadecimal cell, matches that manifest and the preserved historical failure record. Source SHA/path/imports also match the original module entry.

The unchanged verifier SHA-256 is `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c`. Its ordinary row and cell lists each have 849 entries; entry 589 exactly matches base 18481 and the complete original literal. Configuration exponent 53 and initial depth 55 remain fixed.

Independent exact-integer decoding of the original `cell >>> 7` gives 1375 packed bits and 958 encoded actions (66 digit-zero, 351 digit-one and 541 digit-eight). The cutoff exponent is 47, value 140737488355328. Odd words emit digit8 and shift by one; even words emit bit1 as digit1/0 and shift by two, exactly the original expand definition.

## Original failure and observer corrections

The complete original failure record, including raw stdout/stderr, exact argv, exit status, resource observations and hashes, is retained in `original-preflight.json`, SHA-256 `35f2159c2782c900c958a6716ee351ced5895e6e086ab6cd7e00cccd82dff10c`. Its source dataset is `a99bb306a68b365d21f01ed8ab4d2e4ae189af96:verification/erdos1052/session-9464/h3-grid-reconciliation/results/failure-records.json`, SHA-256 `90c6029b3269e9909afb7c4b11397dc7362a2808cada6737a4dc45af3572a1eb`.

The old raw Lean JSON explicitly reports kernel excessive-memory consumption. The recorded compile exited1; neither its external memory watchdog nor its timeout fired. The collector's original OTHER_OR_UNAVAILABLE classification is preserved alongside the more specific raw diagnostic. This historical result remains a failure.

The previous rows728/730/729 review's observer-correction history is explicitly carried forward in original-preflight.json, bound to durable commit0bd7ed1c8d615c9b9a943db833026f53e43da963. Those earlier corrections concerned reversed diagnostic branch widths and JSON object-key ordering; no proof or CI source was changed. This batch directly uses the original shift7/odd-shift1/even-shift2 rule and structural key/value equality. Original module manifests supply SHA/path/imports, while UTF-8 lengths are measured from fetched source. No new observer correction or numerical acceptance is implied by this history.

## Exact templates and complete cursor chain

Binding, ExpectedTypes and the native generator at `f3fe37aab535fe02c5070ab153635caebaeda850` are byte-identical to independently adapted reviewed row714 templates after only complete-cell/row/index/base/cut/count substitutions. Generator SHA-256 is `b06f940ab7761b32f773d28a6e2b1d20921b7f57c7c15c13f880a5857b6c6e9c`. Original shift7, configuration, exception filter, price cache, four guards, action semantics, all cursor fields and continuation after word zero remain unchanged. Native generation supplies untrusted witnesses only.

ExpectedTypes SHA-256 `fa33007d37410b6e900d80c73c4ece715fddeeab8961ad1dfba2f775f10fbee5` states the original table equality and original Boolean test using the complete hexadecimal certificate, plus `(WitegForest.searchMode 18481 53 WitegForest.Mode.ordinary).unresolved = 0`, without extra hypotheses.

All 36 finite Lean sources and full generated metadata were independently fetched. Checkpoints source is 49439 UTF-8 bytes, SHA-256 `f8204773c70ef9f3f03cdcdc0bceefa143b36b480f500007d8f1d5e1b4e3e291`; metadata is 14241 bytes, SHA-256 `319750d87b7112a95adda9f059552fb919f39226a085e5dc0bada321c2ac9b7e`. An independent grammar parsed all 33 complete cursor literals: ordered pending items, depths, options, lower bounds, ordered tags, fraction numerators/denominators and packed words. Metadata and every packed-word suffix match exact integer decoding.

The fixed chain has 32 edges and 960 actions: 29×32+30+2×1. At c030, all 958 encoded instructions have been consumed while 2 pending states remain with word zero. Every terminal one-action edge is included, reaching c032=([],0). Each numerical segment statement retains its exact predecessor/successor and original filter/base 18481/exponent53/ordinary/cutoff `2 ^ 47`.

Accepted source SHA-256 `3618019b85ccbe9a66d52846755507bb7232498986bc64692506a28749cd1e34` contains all 32 imports, 32 indexed edge extractions and 31 cumulative-fuel joins. The unchanged generic `Row696.Composition`, SHA-256 `24c0a6d75d4f36d42d2f169f17c3273783e1bbaf1d55c0a9a814f7cd3cff29e5`, remains imported with fully qualified helper names. All four original bridge guards remain kernel decisions. Acceptance and semantic closure use the original predicates and original soundness theorem.

## Control and coverage review

| Control | SHA-256 |
| --- | --- |
| verify.py | `562d4168d5d3ccba1156b567caec3370862821bd9d2d9e6d8ca3ff3e8a8c3b7d` |
| manifest.json | `2a5276e4891020237f08ff61a70b62dab2ffd38abc42a0aed4d7afa5168d6b62` |
| SegmentAxioms.lean | `72d2d7e42dab4a6642af793cc076ce55662c999de48f7de7ef40140b3560fef6` |
| workflow | `12a3789d67dce0ca0282438dfe9cd33d6a0a85df88ad844e15cb2dabb09314bc` |

All 45 proof-source manifest records and four evidence inputs match exact immutable source bytes and SHA-256 digests. Git blob hashes are additionally checked wherever present. The complete ordered module inventory and all segment audit names match the independent expected construction.

The driver reconstructs byte-for-byte from actual successful row696 driver `190de281203235d39692756988442d96afa5d93536c4215aead93f5d2f1961c0` using row names and 26 documented single-occurrence substitutions. Changes bind only row identity, source pins, exact full-fuel partition, counts and lane split. Compiler/checker flags, source/object integrity checks, strict named-axiom parsing, resource bounds, locking, failure preservation and final success conditions are retained. The workflow is the corresponding exact adaptation of reviewed controls, including uppercase export marker, original certificate and candidate pin. Its reviewed launch is disabled.

The fixed inventory has eight common modules, Binding and Checkpoints, 32 segment modules, Accepted, ExpectedTypes and SegmentAxioms. It requires 45 strict compiles, 45 actual target-only native replays and one exact Lean version gate: 91 proof-tool commands. The 41 named axiom reports are the three inherited scanner names, six row/literal-contract names and checked000 through checked031. The strict parser rejects missing, duplicate, unexpected or unparsed output and permits only propext, Classical.choice and Quot.sound.

Other compiler stdout and all compiler stderr must be empty. Native checker stdout must equal `replaying Module\n`, with empty stderr. Objects begin in an empty isolated tree; source digests are checked before/after compilation and at completion, object digests around replay and at completion. All non-core imports must already be staged.

Bounds remain 1,800MiB Lean heap, 2,200MiB process-group RSS, 300s per command, 2,400s per driver and 45min per job, with two disjoint one-thread segment lanes. Actual source binding, version, strict compile, native replay and complete named-report coverage are necessary for acceptance. Partial completion cannot pass. Original failure streams remain archived.

The Python/YAML syntax receipt was inspected; this independent review did not launch a duplicate numerical Lean run. Target replay uses no `--fresh`; all non-core dependencies must separately compile and replay in the same run. Static source/gate review establishes no numerical row acceptance, registered H3 assembly, root theorem, official stock result or upstream publication.
