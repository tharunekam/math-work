# Independent source and gate review for original row714

Session: `sess-20261214-0603-a4gm`.

## Static result

Static review passes for inactive control commit `f362301c10b23067f28d4aabd6737209011e00d9` and immutable candidate `635bfe5005fb22dc6d78a3058f899c1cf52f2279`. This record describes source, inventory and control checks performed before numerical proof acceptance. Actual terminal CI evidence is reviewed separately.

The exclusive parent claim is `7e4b6141b9114f52ba3238a5c5a05445ba09c2cf`. Original commit `61fa3e91347285df3e135ed9ecc204f34b9a0f56` contains `lemmas/E1052H3Ced9/remaining/CellOrdinary9277.lean`, 1179 UTF-8 bytes, Git blob `63619b2afbfab6ebb6a4c607c6dc9643d7f98f6c`, SHA-256 `1ee954aefec7b3509ee4db7ae934e95bd0528efe15cefda698f1332b274d1031`. Its complete hexadecimal literal agrees with ordinary index 227/base 9277 in the unchanged original verifier. Both original ordinary lists have 849 entries. Verifier SHA-256 remains `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c`.

Independent integer decoding gives 1185 certificate bits and 1178 packed-word bits. The cutoff exponent is 48, cutoff 281474976710656. There are 823 encoded actions: 76 digit-zero, 279 digit-one and 468 digit-eight actions. Configuration exponent 53 and initial depth 55 are retained.

## Full-cursor source review

I independently fetched all 32 finite Lean sources and the complete generated metadata. Binding and the original table-position contract match the immutable source. ExpectedTypes, SHA-256 `307246909793835d4eea6060a63686ffd3cdd13c4cd646e42e4bd218eddc5b57`, is byte-identical to an independently adapted full-literal contract template. Its three statements require the original table equality, the original numeric Boolean on the complete hexadecimal cell and `(WitegForest.searchMode 9277 53 WitegForest.Mode.ordinary).unresolved = 0`, with no extra hypotheses.

The generator at `35617e4f7bf1f92b71f6c0a1b711938ba5fec305`, SHA-256 `366469a32adf26b374dd707319338a464a46e6b80fc7fc76ecd3de73ac55e839`, exactly matches the reviewed row702 generator after complete-cell, row/index/base and explicit cut48/823 substitutions. Original configuration, exception filter, price cache, four guards, action evaluator, full state serializer and zero-word continuation remain unchanged. Native generation is witness production only.

Checkpoints source is 56257 UTF-8 bytes, SHA-256 `ef8d514ed49d1dc4776bee016c8a9e980fe9ddabca34e84fb83f4aa23820b0ef`; metadata is 11698 bytes, SHA-256 `226fe5465487273536df99c088c832bb558b4dfef5496c11d708e65c4bd6e0d0`. I parsed all 29 complete cursor literals with an independent grammar, retaining every depth, option, lower bound, ordered tag list, fraction numerator/denominator, pending-list order and packed word. Every encoded suffix and metadata entry agrees with independent exact integer decoding.

The fixed chain has 28 edges and 825 actions: 25×32+23+2×1. At c026, 823 encoded instructions have been consumed and word zero still has 2 pending states. All 2 one-action terminal edges are present, ending at c028=([],0). Every segment statement checks its exact predecessor/successor cursor and original filter/base 9277/exponent 53/ordinary/cutoff `2 ^ 48` configuration.

Accepted source SHA-256 `d036059469df504c8bb20a0505eb031326126837f5bd5eadff69668484c5c742` contains all 28 segment imports, 28 correctly indexed edge extractions and 27 correctly linked cumulative-fuel joins. It uses the unchanged generic `Row696.Composition` import and fully qualified helpers. All four original bridge guards remain kernel decisions; final acceptance and closure use the original predicates. Generic helper SHA-256 remains `24c0a6d75d4f36d42d2f169f17c3273783e1bbaf1d55c0a9a814f7cd3cff29e5`.

## Exact control and input binding

| File | SHA-256 |
| --- | --- |
| verify.py | `35c1ce2f4107dca0b4b87392cab0f8154ddeef9284299b6b64b01c056c186af2` |
| manifest.json | `98ab0253f4efb95eee0332f0bb1242c713e1dc4b892567d87e060db29aba9a11` |
| inactive launch.json | `17c7d023f7a773b9e9530be8a577342559cfe2871bb1f4781dd07aae62297572` |
| SegmentAxioms.lean | `78a7912bf25000ff29950b65a2b68998135e4b5cff3d6a99add4a0d7ced36474` |
| workflow | `f8bd481ccb17cda57ecc37d23e7f635e0c5bf4eb03d0429d01f9c159b36b5c9d` |

All 41 manifest proof-source byte lengths and SHA-256 digests, plus all four evidence inputs, independently match files fetched at their immutable original/candidate/control revisions. Optional Git blob hashes were additionally checked when present. The exact original certificate/verifier, candidate proof-source manifest, generated metadata and old checker provenance are included. Current candidate common sources were fetched once and independently compared against each row manifest.

I reconstructed this driver from the actual successful row696 driver `190de281203235d39692756988442d96afa5d93536c4215aead93f5d2f1961c0` using only row names and the 26 documented exact, single-occurrence substitutions. The result is byte-identical. Compiler/checker commands, archive/version pins, source/object hashing, strict named-axiom parsing, resource bounds, child cleanup, receipt locking, failure preservation and final acceptance conditions are unchanged.

The workflow matches the reviewed row702 workflow after exact row, candidate, original-certificate and uppercase export-marker substitutions. It pins the event control commit, candidate 635bfe50, original 61fa3e9, checkout/upload action revisions, contents-read permissions and a 45-minute job. Sparse inputs retain Row696.Composition and the old checker-provenance path. Review branches are excluded, and the reviewed launch is disabled.

## Fixed coverage and failure behavior

The inventory is eight common modules, Binding and Checkpoints, 28 segments, Accepted, ExpectedTypes and SegmentAxioms: 41 strict compiles and 41 actual target-only native checker replays, plus one exact version gate, for 83 proof-tool commands. Module names and complete ordered inventory are fixed. The two disjoint segment lanes split at 14; final modules wait for both lanes.

The 37 named reports are three inherited PackedWorklist names, six original/literal contract names and checked000 through checked027. The parser requires exact order and count, rejects missing, duplicate or unexpected names and unparsed text, and permits only propext, Classical.choice and Quot.sound. All other compiler output and all compiler stderr must be empty. Native replay output must equal `replaying Module\n`, with empty stderr.

The isolated object root starts empty. Source digests are checked before/after compilation and at completion; object digests are checked around replay and at completion. Every non-core import must already be staged. Limits remain 1,800 MiB Lean heap, 2,200 MiB process-group RSS, 300 seconds per command, 2,400 seconds per driver and 45 minutes per job, with at most two one-thread segment children. Locked atomic receipts and failure cleanup are retained. Acceptance requires every actual gate and named report; partial completion cannot pass. Export/upload steps preserve both success and failure streams.

The syntax receipt records native Python AST and YAML/schema exit 0 on these exact hashes. I inspected that receipt and did not launch a duplicate numerical Lean run. Independent work here consists of source retrieval, hashing, exact comparison, literal/cursor/assembly parsing and control review.

Actual target-only replay does not use `--fresh`; every non-core dependency must be separately rebuilt and replayed in the same run. This static review establishes no numerical row acceptance, registered H3 assembly, root theorem, official stock result or upstream publication.
