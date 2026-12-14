# Independent source and gate review for original row730

Session: `sess-20261214-0603-a4gm`.

## Static result and original binding

Static review passes for inactive controls `f70cd8978c83dc683d218cf564e7325c0b19edd4` and immutable candidate `8e2b6e47da475ec4464b8caba149bbee9f53c434`. This is a source/control review, not numerical acceptance. The terminal CI receipt is a separate mandatory gate.

The exclusive claim at `4b348dc5ab605a120d4fa4de85095d257e9b871b` was independently read in the shared ledger. Preclaim ledger `f94836eee58578448103289ec9feafc16c0ea3a7` had no exact selected row/base/module owner or completion; unrelated occurrences of a number were distinguished from packet ownership.

Original commit `61fa3e91347285df3e135ed9ecc204f34b9a0f56` contains `lemmas/E1052H3Ced9/remaining/CellOrdinary10853.lean`, 1228 UTF-8 bytes, Git blob `bc3662cf5b65d38a0e190d66826573f0397464ef`, SHA-256 `ef77097af1b7d7412dd9a60f908d9a69c2c6601fa51e4bdb8b8ee03a4bec67a4`. The original packet manifest SHA-256 is `bc584fd8dc3db0839f6f8ecc4d51be070a49ba76937fe02f266e5df9d8b61a04`. Complete original row key/value equality, including the full hexadecimal cell, matches that manifest and the preserved historical failure record. Source SHA/path/imports also match the original module entry.

The unchanged verifier SHA-256 is `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c`. Its ordinary row and cell lists each have 849 entries; entry 283 exactly matches base 10853 and the complete original literal. Configuration exponent 53 and initial depth 55 remain fixed.

Independent exact-integer decoding of the original `cell >>> 7` gives 1266 packed bits and 898 encoded actions (61 digit-zero, 307 digit-one and 530 digit-eight). The cutoff exponent is 48, value 281474976710656. Odd words emit digit8 and shift by one; even words emit bit1 as digit1/0 and shift by two, exactly the original expand definition.

## Original failure and observer corrections

The complete original failure record, including raw stdout/stderr, exact argv, exit status, resource observations and hashes, is retained in `original-preflight.json`, SHA-256 `cb4b52c891eaa88120651905609ab6ef26a4b9247b5b95f2dbeea74c986ce0da`. Its source dataset is `a99bb306a68b365d21f01ed8ab4d2e4ae189af96:verification/erdos1052/session-9464/h3-grid-reconciliation/results/failure-records.json`, SHA-256 `90c6029b3269e9909afb7c4b11397dc7362a2808cada6737a4dc45af3572a1eb`.

The old raw Lean JSON explicitly reports kernel excessive-memory consumption. The recorded compile exited1; neither its external memory watchdog nor its timeout fired. The collector's original OTHER_OR_UNAVAILABLE classification is preserved alongside the more specific raw diagnostic. This historical result remains a failure.

Two observer-only mistakes were corrected before any proof acceptance or publication. An initial diagnostic used reversed packed branch widths; the exact original expand source was inspected and counts were recomputed correctly. An initial JSON.stringify comparison treated object key ordering as semantic; exact key sets and recursive key/value equality established identity. Original module manifests do not supply byte lengths, so their SHA/path/import fields were checked and UTF-8 length was measured from fetched source. No candidate, proof, evaluator, CI gate or historical failure record was modified by these corrections.

## Exact templates and complete cursor chain

Binding, ExpectedTypes and the native generator at `20f8468a6020090d04729e5e19a282c1af3fece4` are byte-identical to independently adapted reviewed row714 templates after only complete-cell/row/index/base/cut/count substitutions. Generator SHA-256 is `f0ca522d41cacab88eb57275672922be984758d4d89182c956f2601a2ae4a0cf`. Original shift7, configuration, exception filter, price cache, four guards, action semantics, all cursor fields and continuation after word zero remain unchanged. Native generation supplies untrusted witnesses only.

ExpectedTypes SHA-256 `fe6a85fe04fad4fa0f06165f3a4edfdec61bfa0b717698c5dd81c13dc7599c51` states the original table equality and original Boolean test using the complete hexadecimal certificate, plus `(WitegForest.searchMode 10853 53 WitegForest.Mode.ordinary).unresolved = 0`, without extra hypotheses.

All 36 finite Lean sources and full generated metadata were independently fetched. Checkpoints source is 44508 UTF-8 bytes, SHA-256 `9909b3fc98fd431a4ee2881cd8d8fda3e02a131ad255439b6bdd762fa70a0114`; metadata is 13345 bytes, SHA-256 `7a931bb4a221f93adb87bc0ae7a10759a1fa458463e7fbc2713cf32f2ddb7fd9`. An independent grammar parsed all 33 complete cursor literals: ordered pending items, depths, options, lower bounds, ordered tags, fraction numerators/denominators and packed words. Metadata and every packed-word suffix match exact integer decoding.

The fixed chain has 32 edges and 901 actions: 28×32+2+3×1. At c029, all 898 encoded instructions have been consumed while 3 pending states remain with word zero. Every terminal one-action edge is included, reaching c032=([],0). Each numerical segment statement retains its exact predecessor/successor and original filter/base 10853/exponent53/ordinary/cutoff `2 ^ 48`.

Accepted source SHA-256 `5a8c1e92e80b05189d0507561a41e303888fdb7b98e1e54f420531c5400fec1d` contains all 32 imports, 32 indexed edge extractions and 31 cumulative-fuel joins. The unchanged generic `Row696.Composition`, SHA-256 `24c0a6d75d4f36d42d2f169f17c3273783e1bbaf1d55c0a9a814f7cd3cff29e5`, remains imported with fully qualified helper names. All four original bridge guards remain kernel decisions. Acceptance and semantic closure use the original predicates and original soundness theorem.

## Control and coverage review

| Control | SHA-256 |
| --- | --- |
| verify.py | `5f50ef8ddfcf9e66bf5c75990d51ea0735098ab56fdb4528b0c0a72d202ae7a1` |
| manifest.json | `d295d046991103e37ce067fc7a587f68938412a7cd56b163f3b0efefdcf4055c` |
| SegmentAxioms.lean | `cd2da6cb34a027ae58c43d500fb82c966a15092a31146d9c0e94d1d895c8270a` |
| workflow | `e2ae119d5a18ad7d3e5984bd056712dd69225b90cc93488b2af98e4b532715bc` |

All 45 proof-source manifest records and four evidence inputs match exact immutable source bytes and SHA-256 digests. Git blob hashes are additionally checked wherever present. The complete ordered module inventory and all segment audit names match the independent expected construction.

The driver reconstructs byte-for-byte from actual successful row696 driver `190de281203235d39692756988442d96afa5d93536c4215aead93f5d2f1961c0` using row names and 26 documented single-occurrence substitutions. Changes bind only row identity, source pins, exact full-fuel partition, counts and lane split. Compiler/checker flags, source/object integrity checks, strict named-axiom parsing, resource bounds, locking, failure preservation and final success conditions are retained. The workflow is the corresponding exact adaptation of reviewed controls, including uppercase export marker, original certificate and candidate pin. Its reviewed launch is disabled.

The fixed inventory has eight common modules, Binding and Checkpoints, 32 segment modules, Accepted, ExpectedTypes and SegmentAxioms. It requires 45 strict compiles, 45 actual target-only native replays and one exact Lean version gate: 91 proof-tool commands. The 41 named axiom reports are the three inherited scanner names, six row/literal-contract names and checked000 through checked031. The strict parser rejects missing, duplicate, unexpected or unparsed output and permits only propext, Classical.choice and Quot.sound.

Other compiler stdout and all compiler stderr must be empty. Native checker stdout must equal `replaying Module\n`, with empty stderr. Objects begin in an empty isolated tree; source digests are checked before/after compilation and at completion, object digests around replay and at completion. All non-core imports must already be staged.

Bounds remain 1,800MiB Lean heap, 2,200MiB process-group RSS, 300s per command, 2,400s per driver and 45min per job, with two disjoint one-thread segment lanes. Actual source binding, version, strict compile, native replay and complete named-report coverage are necessary for acceptance. Partial completion cannot pass. Original failure streams remain archived.

The Python/YAML syntax receipt was inspected; this independent review did not launch a duplicate numerical Lean run. Target replay uses no `--fresh`; all non-core dependencies must separately compile and replay in the same run. Static source/gate review establishes no numerical row acceptance, registered H3 assembly, root theorem, official stock result or upstream publication.
