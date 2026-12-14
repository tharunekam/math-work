# Independent source and gate review for original row702

Session: `sess-20261214-0603-a4gm`.

## Static result

Static review passes for inactive control commit `0ac17acdddd3151b85ca47fa918c6b102fcf391d` and immutable candidate `088aa2517af16fdc50c81ab93d74687ab75a564c`. This record describes source, inventory and control checks performed before numerical proof acceptance. The actual terminal CI receipt is a separate gate.

The claim was independently read at `beef7c8dafcb24712637072297fc776a443d1fe5`. Original commit `61fa3e91347285df3e135ed9ecc204f34b9a0f56` contains `CellOrdinary13697.lean`, 1,152 UTF-8 bytes, Git blob `126a3b52aa4d1c5f216bddf277444d1e85e95821`, SHA-256 `9799b7810bfc4d838020a395a395e7f6b2ab8b495e1eee27385490168568294b`. Its full literal matches ordinary index 403/base 13697 in the unchanged original verifier. Both original ordinary lists have 849 entries. Verifier SHA-256 remains `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c`.

Independent integer decoding gives 1,122 certificate bits and 1,115 packed-word bits. The cut exponent is 49, cutoff 562,949,953,421,312. There are 786 encoded actions: 50 digit-zero, 279 digit-one and 457 digit-eight actions. Configuration exponent 53 and initial depth 55 are retained.

## Full-cursor source review

I independently fetched all 31 finite Lean sources and the complete generated metadata. The exact Binding literal and original table-position contract match the immutable original source. ExpectedTypes, SHA-256 `f66f256ae51c8ed61034078d145ada5ce4ccfb955a26a88aadea294ddd4ab19e`, is byte-identical to an independently adapted full-literal contract template. It requires the original table equality, original numeric Boolean on the full hexadecimal cell and `(WitegForest.searchMode 13697 53 WitegForest.Mode.ordinary).unresolved = 0`, without extra hypotheses.

The generator at `8b6fcd620770566c7aa749aacb851af863af450c`, SHA-256 `cd8c38e200fc8e47656bb5006d48aa67a4fe7165ef556d5bc76a2425a488b49c`, exactly matches the reviewed preceding generator after full-cell, row/index/base and explicit cut49/786 substitutions. Original configuration, exception filter, price cache, four guards, action evaluator, complete state serializer and zero-word continuation are unchanged. Native generation remains witness production only.

Checkpoints source is 44,368 UTF-8 bytes, SHA-256 `130f340007cba3103fd24af58410167e1517a6fcefe24b4a20df0d5a3f4ebd1e`; metadata is 10,963 bytes, SHA-256 `29509f8f11d9167b3b53e4a306b25452f950ab336e1ec4f53ad30a21e7d3d085`. I parsed all 28 complete cursor literals with an independent grammar. Every depth, option, lower bound, ordered tag list, fraction numerator/denominator, pending-list order and packed word is retained. All packed-word suffixes and metadata agree with independent exact integer decoding.

The fixed chain has 27 edges and 788 actions: 24×32+18+1+1. At c025, 786 encoded instructions have been consumed and word zero still has two pending states. Both one-action terminal edges are present, ending at c027=([],0). Every segment statement checks its exact predecessor/successor and original filter/base 13697/exponent 53/ordinary/cutoff `2 ^ 49` configuration.

Accepted source SHA-256 `c73960311a45fc3c50322097848d43186527396a329b3a27cc31afa8e83b4b08` contains all 27 segment imports, 27 correctly indexed edge extractions and 26 correctly linked cumulative-fuel joins. It uses the unchanged generic `Row696.Composition` import and fully qualified helpers. The four original bridge guards remain kernel decisions; final acceptance and closure use the original predicates. The reused generic source SHA-256 is `24c0a6d75d4f36d42d2f169f17c3273783e1bbaf1d55c0a9a814f7cd3cff29e5`.

## Exact control and input binding

| File | SHA-256 |
| --- | --- |
| verify.py | `9dd5726a433e8b2ab56ea438ec38245f0a0e75932d98db20ffc7ea6fbd71ba3c` |
| manifest.json | `fd9cb39347612aefe63c7865d7f6b379e40cc2b45f8f22c6ea27ccc3bd14d6bd` |
| inactive launch.json | `ccc265e7c11fd260f001185dbba61dae1dc669db344c913136bf30b323aea3f7` |
| SegmentAxioms.lean | `f3312fdf350d9732659bf7f0c9d7f02f46d35f3af42b0f5707e84c8107da2b2c` |
| workflow | `c21361ba56153e596a86d95e4581c13463f6b818ce7c6187ffa6e2e2e489a3e7` |

All 40 manifest proof-source byte lengths and SHA-256 digests, and all four evidence inputs, were independently matched to files fetched at their immutable original/candidate/control revisions. Optional Git-blob fields were additionally compared when present. The exact original certificate and verifier inputs, the candidate proof-source manifest, generated metadata and prior checker provenance are included.

I independently reconstructed the new driver from the actual successful row696 driver `190de281203235d39692756988442d96afa5d93536c4215aead93f5d2f1961c0`, using only documented row names and 25 exact substitutions. The result is byte-identical. Compiler/checker commands, archive/version pins, source/object hashing, strict named-axiom parsing, resource bounds, child cleanup, receipt locking, failure preservation and final acceptance conditions are unchanged.

The workflow matches the preceding reviewed workflow after exact row, candidate, original-certificate and uppercase export-marker substitutions. A preliminary text comparison omitted the expected uppercase marker renaming; inspecting its sole differing line and adding that explicit mapping resolved the comparison. No source or CI check changed. The workflow pins the exact event control commit, candidate 088aa251, original 61fa, checkout/upload action revisions, contents-read permissions and a 45-minute job. Sparse inputs include the unchanged Row696 helper and checker-provenance path. Review-branch execution is excluded and the reviewed launch is disabled.

## Fixed coverage and failure behavior

The inventory is eight common modules, Binding and Checkpoints, 27 segments, Accepted, ExpectedTypes and SegmentAxioms: 40 strict compiles and 40 actual target-only native checker replays, plus one exact version gate, for 81 proof-tool commands. Module names and ordered inventory are fixed. The two disjoint segment workers split at 14; final modules wait for both lanes.

The 36 named reports are the three inherited PackedWorklist names, six original/literal contract names and checked000 through checked026. The strict parser requires exact order and count, rejects missing/duplicate/unexpected names and unparsed text, and permits only propext, Classical.choice and Quot.sound. Other compiler output and all compiler stderr must be empty. Native replay output must be exactly `replaying Module\n`, with empty stderr.

The isolated object root must start empty. Source hashes are checked before and after compilation and at completion; object hashes are checked around replay and at completion. Every non-core import must be previously staged. Limits remain 1,800 MiB Lean heap, 2,200 MiB process-group RSS, 300 seconds per command, 2,400 seconds per driver and 45 minutes per job, with at most two one-thread segment children. Receipt locking, atomic writes and failure cleanup are preserved. Acceptance requires every actual gate and named report; partial completion cannot pass. Export/upload steps preserve success and failure streams.

The published syntax receipt records native Python AST and YAML/schema exit 0 on these exact hashes. I inspected that receipt and did not perform a duplicate numerical Lean run. My independent checks were source retrieval, hashing, exact comparison and cursor/assembly parsing.

Actual target-only replay does not use `--fresh`; every non-core dependency must be separately rebuilt and replayed in the same run. This review does not establish the registered H3 assembly, root theorem, official stock checker or upstream publication.
