# Independent source and gate review for original row728

Session: `sess-20261214-0603-a4gm`.

## Static result and original binding

Static review passes for inactive controls `e708436ec2217c7ff0cad7b34b182a4b9f0680bd` and immutable candidate `8e2b6e47da475ec4464b8caba149bbee9f53c434`. This is a source/control review, not numerical acceptance. The terminal CI receipt is a separate mandatory gate.

The exclusive claim at `4b348dc5ab605a120d4fa4de85095d257e9b871b` was independently read in the shared ledger. Preclaim ledger `f94836eee58578448103289ec9feafc16c0ea3a7` had no exact selected row/base/module owner or completion; unrelated occurrences of a number were distinguished from packet ownership.

Original commit `61fa3e91347285df3e135ed9ecc204f34b9a0f56` contains `lemmas/E1052H3Ced9/remaining/CellOrdinary21893.lean`, 1216 UTF-8 bytes, Git blob `a297b4d8068cc317968919ffec0d8be9ac7950aa`, SHA-256 `64deb6ffa78767728f6ec9dd5139a0bbc048f59e0bb738dc940e2c6fed363f56`. The original packet manifest SHA-256 is `bc584fd8dc3db0839f6f8ecc4d51be070a49ba76937fe02f266e5df9d8b61a04`. Complete original row key/value equality, including the full hexadecimal cell, matches that manifest and the preserved historical failure record. Source SHA/path/imports also match the original module entry.

The unchanged verifier SHA-256 is `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c`. Its ordinary row and cell lists each have 849 entries; entry 729 exactly matches base 21893 and the complete original literal. Configuration exponent 53 and initial depth 55 remain fixed.

Independent exact-integer decoding of the original `cell >>> 7` gives 1242 packed bits and 879 encoded actions (49 digit-zero, 314 digit-one and 516 digit-eight). The cutoff exponent is 47, value 140737488355328. Odd words emit digit8 and shift by one; even words emit bit1 as digit1/0 and shift by two, exactly the original expand definition.

## Original failure and observer corrections

The complete original failure record, including raw stdout/stderr, exact argv, exit status, resource observations and hashes, is retained in `original-preflight.json`, SHA-256 `d0be08d4e498ead85c434f9dfc7538a1295c2bb659518914fd83911e0f1310f7`. Its source dataset is `a99bb306a68b365d21f01ed8ab4d2e4ae189af96:verification/erdos1052/session-9464/h3-grid-reconciliation/results/failure-records.json`, SHA-256 `90c6029b3269e9909afb7c4b11397dc7362a2808cada6737a4dc45af3572a1eb`.

The old raw Lean JSON explicitly reports kernel excessive-memory consumption. The recorded compile exited1; neither its external memory watchdog nor its timeout fired. The collector's original OTHER_OR_UNAVAILABLE classification is preserved alongside the more specific raw diagnostic. This historical result remains a failure.

Two observer-only mistakes were corrected before any proof acceptance or publication. An initial diagnostic used reversed packed branch widths; the exact original expand source was inspected and counts were recomputed correctly. An initial JSON.stringify comparison treated object key ordering as semantic; exact key sets and recursive key/value equality established identity. Original module manifests do not supply byte lengths, so their SHA/path/import fields were checked and UTF-8 length was measured from fetched source. No candidate, proof, evaluator, CI gate or historical failure record was modified by these corrections.

## Exact templates and complete cursor chain

Binding, ExpectedTypes and the native generator at `20f8468a6020090d04729e5e19a282c1af3fece4` are byte-identical to independently adapted reviewed row714 templates after only complete-cell/row/index/base/cut/count substitutions. Generator SHA-256 is `07b4d3da3cac2b28874f75db599aad311b0193540dc1a564aba2ec84e01db36f`. Original shift7, configuration, exception filter, price cache, four guards, action semantics, all cursor fields and continuation after word zero remain unchanged. Native generation supplies untrusted witnesses only.

ExpectedTypes SHA-256 `6cfe26cc14fadd6402c5bfa711ddb6073446869bad7de1f6e0aec174d889597e` states the original table equality and original Boolean test using the complete hexadecimal certificate, plus `(WitegForest.searchMode 21893 53 WitegForest.Mode.ordinary).unresolved = 0`, without extra hypotheses.

All 34 finite Lean sources and full generated metadata were independently fetched. Checkpoints source is 43232 UTF-8 bytes, SHA-256 `63921b4022eee84c9e2e864927cca69d20c6baf3ba391cf91f626e0060a4a129`; metadata is 12648 bytes, SHA-256 `93fecb4deac9a5a8b018734d645e0b2fc55332d3f82da2c4481b8dcae4e95e01`. An independent grammar parsed all 31 complete cursor literals: ordered pending items, depths, options, lower bounds, ordered tags, fraction numerators/denominators and packed words. Metadata and every packed-word suffix match exact integer decoding.

The fixed chain has 30 edges and 881 actions: 27×32+15+2×1. At c028, all 879 encoded instructions have been consumed while 2 pending states remain with word zero. Every terminal one-action edge is included, reaching c030=([],0). Each numerical segment statement retains its exact predecessor/successor and original filter/base 21893/exponent53/ordinary/cutoff `2 ^ 47`.

Accepted source SHA-256 `f765d77102016cac6703f74457e258d0f84198ee88e9d8d955841e4d90f13fd9` contains all 30 imports, 30 indexed edge extractions and 29 cumulative-fuel joins. The unchanged generic `Row696.Composition`, SHA-256 `24c0a6d75d4f36d42d2f169f17c3273783e1bbaf1d55c0a9a814f7cd3cff29e5`, remains imported with fully qualified helper names. All four original bridge guards remain kernel decisions. Acceptance and semantic closure use the original predicates and original soundness theorem.

## Control and coverage review

| Control | SHA-256 |
| --- | --- |
| verify.py | `58de428af8b4ccb940dea7eeb0374dad21016237f80bbffe32ec018056b1e8ed` |
| manifest.json | `db3a475597b82dff39c0c9a5e45647b2fded5208e6f7bfd58a2feb68699b7bb8` |
| SegmentAxioms.lean | `ba78237c60fd8a3790093f8e972b3f24efdf7a026a630c40c9a4b04a948d9d1b` |
| workflow | `9fc4b059b117d5d7d091dce104a3c316049782623d2b2b6e5a4fb262a1af7158` |

All 43 proof-source manifest records and four evidence inputs match exact immutable source bytes and SHA-256 digests. Git blob hashes are additionally checked wherever present. The complete ordered module inventory and all segment audit names match the independent expected construction.

The driver reconstructs byte-for-byte from actual successful row696 driver `190de281203235d39692756988442d96afa5d93536c4215aead93f5d2f1961c0` using row names and 26 documented single-occurrence substitutions. Changes bind only row identity, source pins, exact full-fuel partition, counts and lane split. Compiler/checker flags, source/object integrity checks, strict named-axiom parsing, resource bounds, locking, failure preservation and final success conditions are retained. The workflow is the corresponding exact adaptation of reviewed controls, including uppercase export marker, original certificate and candidate pin. Its reviewed launch is disabled.

The fixed inventory has eight common modules, Binding and Checkpoints, 30 segment modules, Accepted, ExpectedTypes and SegmentAxioms. It requires 43 strict compiles, 43 actual target-only native replays and one exact Lean version gate: 87 proof-tool commands. The 39 named axiom reports are the three inherited scanner names, six row/literal-contract names and checked000 through checked029. The strict parser rejects missing, duplicate, unexpected or unparsed output and permits only propext, Classical.choice and Quot.sound.

Other compiler stdout and all compiler stderr must be empty. Native checker stdout must equal `replaying Module\n`, with empty stderr. Objects begin in an empty isolated tree; source digests are checked before/after compilation and at completion, object digests around replay and at completion. All non-core imports must already be staged.

Bounds remain 1,800MiB Lean heap, 2,200MiB process-group RSS, 300s per command, 2,400s per driver and 45min per job, with two disjoint one-thread segment lanes. Actual source binding, version, strict compile, native replay and complete named-report coverage are necessary for acceptance. Partial completion cannot pass. Original failure streams remain archived.

The Python/YAML syntax receipt was inspected; this independent review did not launch a duplicate numerical Lean run. Target replay uses no `--fresh`; all non-core dependencies must separately compile and replay in the same run. Static source/gate review establishes no numerical row acceptance, registered H3 assembly, root theorem, official stock result or upstream publication.
