# Independent source and gate review for original row729

Session: `sess-20261214-0603-a4gm`.

## Static result and original binding

Static review passes for inactive controls `f21418c420978c5abe1e004653785f92c5986c52` and immutable candidate `8e2b6e47da475ec4464b8caba149bbee9f53c434`. This is a source/control review, not numerical acceptance. The terminal CI receipt is a separate mandatory gate.

The exclusive claim at `4b348dc5ab605a120d4fa4de85095d257e9b871b` was independently read in the shared ledger. Preclaim ledger `f94836eee58578448103289ec9feafc16c0ea3a7` had no exact selected row/base/module owner or completion; unrelated occurrences of a number were distinguished from packet ownership.

Original commit `61fa3e91347285df3e135ed9ecc204f34b9a0f56` contains `lemmas/E1052H3Ced9/remaining/CellOrdinary7537.lean`, 1215 UTF-8 bytes, Git blob `5f6eaab815883d553ec58f9be3cc8a6fb6255951`, SHA-256 `4ec52f2e046a416f3998620df3c43a534301ea67300dd1de0a2e6cf13c78f785`. The original packet manifest SHA-256 is `bc584fd8dc3db0839f6f8ecc4d51be070a49ba76937fe02f266e5df9d8b61a04`. Complete original row key/value equality, including the full hexadecimal cell, matches that manifest and the preserved historical failure record. Source SHA/path/imports also match the original module entry.

The unchanged verifier SHA-256 is `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c`. Its ordinary row and cell lists each have 849 entries; entry 165 exactly matches base 7537 and the complete original literal. Configuration exponent 53 and initial depth 55 remain fixed.

Independent exact-integer decoding of the original `cell >>> 7` gives 1252 packed bits and 900 encoded actions (54 digit-zero, 298 digit-one and 548 digit-eight). The cutoff exponent is 49, value 562949953421312. Odd words emit digit8 and shift by one; even words emit bit1 as digit1/0 and shift by two, exactly the original expand definition.

## Original failure and observer corrections

The complete original failure record, including raw stdout/stderr, exact argv, exit status, resource observations and hashes, is retained in `original-preflight.json`, SHA-256 `70d59e9459c5a520117fc572fd0f40a205a9c9d986e27b87ef5674bc7c6472bf`. Its source dataset is `a99bb306a68b365d21f01ed8ab4d2e4ae189af96:verification/erdos1052/session-9464/h3-grid-reconciliation/results/failure-records.json`, SHA-256 `90c6029b3269e9909afb7c4b11397dc7362a2808cada6737a4dc45af3572a1eb`.

The old raw Lean JSON explicitly reports kernel excessive-memory consumption. The recorded compile exited1; neither its external memory watchdog nor its timeout fired. The collector's original OTHER_OR_UNAVAILABLE classification is preserved alongside the more specific raw diagnostic. This historical result remains a failure.

Two observer-only mistakes were corrected before any proof acceptance or publication. An initial diagnostic used reversed packed branch widths; the exact original expand source was inspected and counts were recomputed correctly. An initial JSON.stringify comparison treated object key ordering as semantic; exact key sets and recursive key/value equality established identity. Original module manifests do not supply byte lengths, so their SHA/path/import fields were checked and UTF-8 length was measured from fetched source. No candidate, proof, evaluator, CI gate or historical failure record was modified by these corrections.

## Exact templates and complete cursor chain

Binding, ExpectedTypes and the native generator at `20f8468a6020090d04729e5e19a282c1af3fece4` are byte-identical to independently adapted reviewed row714 templates after only complete-cell/row/index/base/cut/count substitutions. Generator SHA-256 is `360b6bf45d98732279e470c73a3f158ec0bdeb7c9edef5075ad6a422d113998c`. Original shift7, configuration, exception filter, price cache, four guards, action semantics, all cursor fields and continuation after word zero remain unchanged. Native generation supplies untrusted witnesses only.

ExpectedTypes SHA-256 `bbbfad359b815f5b5dba3bf6e80594d872fae1b34a682cc9ba8ea26e25b5af57` states the original table equality and original Boolean test using the complete hexadecimal certificate, plus `(WitegForest.searchMode 7537 53 WitegForest.Mode.ordinary).unresolved = 0`, without extra hypotheses.

All 38 finite Lean sources and full generated metadata were independently fetched. Checkpoints source is 44149 UTF-8 bytes, SHA-256 `d962cd55be7170da7cfc101e832954f106347103f9c16980d89b897f91bfc0e1`; metadata is 13641 bytes, SHA-256 `342a873e4eb45f2744d2a3e5ebb6058fa24dcff872074f223c7b53c8957ddc55`. An independent grammar parsed all 35 complete cursor literals: ordered pending items, depths, options, lower bounds, ordered tags, fraction numerators/denominators and packed words. Metadata and every packed-word suffix match exact integer decoding.

The fixed chain has 34 edges and 905 actions: 28×32+4+5×1. At c029, all 900 encoded instructions have been consumed while 5 pending states remain with word zero. Every terminal one-action edge is included, reaching c034=([],0). Each numerical segment statement retains its exact predecessor/successor and original filter/base 7537/exponent53/ordinary/cutoff `2 ^ 49`.

Accepted source SHA-256 `275ed2b0abe77dc8ee7b493cf32334e76fac151ee79ac6a7bb5dcf8a2262850b` contains all 34 imports, 34 indexed edge extractions and 33 cumulative-fuel joins. The unchanged generic `Row696.Composition`, SHA-256 `24c0a6d75d4f36d42d2f169f17c3273783e1bbaf1d55c0a9a814f7cd3cff29e5`, remains imported with fully qualified helper names. All four original bridge guards remain kernel decisions. Acceptance and semantic closure use the original predicates and original soundness theorem.

## Control and coverage review

| Control | SHA-256 |
| --- | --- |
| verify.py | `6064edc41328f35e628532a43e43c39d9a5351cd5e49b2d1f1c7d166bf0141d0` |
| manifest.json | `c59bf6be7c3db551a6ef32662d276b0d9b9d97b42be3de53236a1fbc23b66f73` |
| SegmentAxioms.lean | `570d80d79b61f55b331b82aa2249fd22a872b263a95fd81edfcd6d44afe8b614` |
| workflow | `6079dbd9bc50c2ec331a4db37cb5341c497b69270e780f61097b2e4b1e6d7e42` |

All 47 proof-source manifest records and four evidence inputs match exact immutable source bytes and SHA-256 digests. Git blob hashes are additionally checked wherever present. The complete ordered module inventory and all segment audit names match the independent expected construction.

The driver reconstructs byte-for-byte from actual successful row696 driver `190de281203235d39692756988442d96afa5d93536c4215aead93f5d2f1961c0` using row names and 26 documented single-occurrence substitutions. Changes bind only row identity, source pins, exact full-fuel partition, counts and lane split. Compiler/checker flags, source/object integrity checks, strict named-axiom parsing, resource bounds, locking, failure preservation and final success conditions are retained. The workflow is the corresponding exact adaptation of reviewed controls, including uppercase export marker, original certificate and candidate pin. Its reviewed launch is disabled.

The fixed inventory has eight common modules, Binding and Checkpoints, 34 segment modules, Accepted, ExpectedTypes and SegmentAxioms. It requires 47 strict compiles, 47 actual target-only native replays and one exact Lean version gate: 95 proof-tool commands. The 43 named axiom reports are the three inherited scanner names, six row/literal-contract names and checked000 through checked033. The strict parser rejects missing, duplicate, unexpected or unparsed output and permits only propext, Classical.choice and Quot.sound.

Other compiler stdout and all compiler stderr must be empty. Native checker stdout must equal `replaying Module\n`, with empty stderr. Objects begin in an empty isolated tree; source digests are checked before/after compilation and at completion, object digests around replay and at completion. All non-core imports must already be staged.

Bounds remain 1,800MiB Lean heap, 2,200MiB process-group RSS, 300s per command, 2,400s per driver and 45min per job, with two disjoint one-thread segment lanes. Actual source binding, version, strict compile, native replay and complete named-report coverage are necessary for acceptance. Partial completion cannot pass. Original failure streams remain archived.

The Python/YAML syntax receipt was inspected; this independent review did not launch a duplicate numerical Lean run. Target replay uses no `--fresh`; all non-core dependencies must separately compile and replay in the same run. Static source/gate review establishes no numerical row acceptance, registered H3 assembly, root theorem, official stock result or upstream publication.
