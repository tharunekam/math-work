# Independent source and gate review for original row709

Session: `sess-20261214-0603-a4gm`.

## Static result

Static review passes for inactive control commit `84a9e85e99b71f850ae22c8cef306f2c71d703f7` and immutable candidate `635bfe5005fb22dc6d78a3058f899c1cf52f2279`. This record describes source, inventory and control checks performed before numerical proof acceptance. Actual terminal CI evidence is reviewed separately.

The exclusive parent claim is `7e4b6141b9114f52ba3238a5c5a05445ba09c2cf`. Original commit `61fa3e91347285df3e135ed9ecc204f34b9a0f56` contains `lemmas/E1052H3Ced9/remaining/CellOrdinary10993.lean`, 1174 UTF-8 bytes, Git blob `217e680e78faa74a20af56bd2cc86cc3f02cc8b7`, SHA-256 `13af21c79c39d662e67bfc53199e3e956089124b97ece881b569dfbf0e71820a`. Its complete hexadecimal literal agrees with ordinary index 289/base 10993 in the unchanged original verifier. Both original ordinary lists have 849 entries. Verifier SHA-256 remains `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c`.

Independent integer decoding gives 1166 certificate bits and 1159 packed-word bits. The cutoff exponent is 47, cutoff 140737488355328. There are 807 encoded actions: 77 digit-zero, 275 digit-one and 455 digit-eight actions. Configuration exponent 53 and initial depth 55 are retained.

## Full-cursor source review

I independently fetched all 34 finite Lean sources and the complete generated metadata. Binding and the original table-position contract match the immutable source. ExpectedTypes, SHA-256 `f2205ee86f49b231d0275df1097cf9952117f385fd83c8a685dabba4cd6d9da4`, is byte-identical to an independently adapted full-literal contract template. Its three statements require the original table equality, the original numeric Boolean on the complete hexadecimal cell and `(WitegForest.searchMode 10993 53 WitegForest.Mode.ordinary).unresolved = 0`, with no extra hypotheses.

The generator at `35617e4f7bf1f92b71f6c0a1b711938ba5fec305`, SHA-256 `85828f29d695b576875ef4a735ae445bb28b18bab43781f91b3a8de478388df1`, exactly matches the reviewed row702 generator after complete-cell, row/index/base and explicit cut47/807 substitutions. Original configuration, exception filter, price cache, four guards, action evaluator, full state serializer and zero-word continuation remain unchanged. Native generation is witness production only.

Checkpoints source is 49056 UTF-8 bytes, SHA-256 `8253e4e017e7c1e80aa04143e684351acfcb12f0bfa6b49311607904bb059aa5`; metadata is 11889 bytes, SHA-256 `daf02c0c92aef56196207e2c5f52a11d116ed5951083821ef061e4d52f1ecf8a`. I parsed all 31 complete cursor literals with an independent grammar, retaining every depth, option, lower bound, ordered tag list, fraction numerator/denominator, pending-list order and packed word. Every encoded suffix and metadata entry agrees with independent exact integer decoding.

The fixed chain has 30 edges and 811 actions: 25×32+7+4×1. At c026, 807 encoded instructions have been consumed and word zero still has 4 pending states. All 4 one-action terminal edges are present, ending at c030=([],0). Every segment statement checks its exact predecessor/successor cursor and original filter/base 10993/exponent 53/ordinary/cutoff `2 ^ 47` configuration.

Accepted source SHA-256 `017407be69a43f4d2044d828ea8cdeadfb289eb6932c2753b64bed51acdcfa8a` contains all 30 segment imports, 30 correctly indexed edge extractions and 29 correctly linked cumulative-fuel joins. It uses the unchanged generic `Row696.Composition` import and fully qualified helpers. All four original bridge guards remain kernel decisions; final acceptance and closure use the original predicates. Generic helper SHA-256 remains `24c0a6d75d4f36d42d2f169f17c3273783e1bbaf1d55c0a9a814f7cd3cff29e5`.

## Exact control and input binding

| File | SHA-256 |
| --- | --- |
| verify.py | `6bbefa7cd1800c715c81df06332ca670eb59dd3085d47912c7a75fe32695f739` |
| manifest.json | `7061ec2f6fa126689b3aa503db8603448b5912a83e52c1bd9acb3d46d8206606` |
| inactive launch.json | `17c7d023f7a773b9e9530be8a577342559cfe2871bb1f4781dd07aae62297572` |
| SegmentAxioms.lean | `32272ed25b9d5e1f4070c5d29b49bb33cd447d90a485cac265d7c344dcd21377` |
| workflow | `b6f5538813a73ced99b380f85b55cc1b3a52ec73477a192682867f21002fa1ab` |

All 43 manifest proof-source byte lengths and SHA-256 digests, plus all four evidence inputs, independently match files fetched at their immutable original/candidate/control revisions. Optional Git blob hashes were additionally checked when present. The exact original certificate/verifier, candidate proof-source manifest, generated metadata and old checker provenance are included. Current candidate common sources were fetched once and independently compared against each row manifest.

I reconstructed this driver from the actual successful row696 driver `190de281203235d39692756988442d96afa5d93536c4215aead93f5d2f1961c0` using only row names and the 26 documented exact, single-occurrence substitutions. The result is byte-identical. Compiler/checker commands, archive/version pins, source/object hashing, strict named-axiom parsing, resource bounds, child cleanup, receipt locking, failure preservation and final acceptance conditions are unchanged.

The workflow matches the reviewed row702 workflow after exact row, candidate, original-certificate and uppercase export-marker substitutions. It pins the event control commit, candidate 635bfe50, original 61fa3e9, checkout/upload action revisions, contents-read permissions and a 45-minute job. Sparse inputs retain Row696.Composition and the old checker-provenance path. Review branches are excluded, and the reviewed launch is disabled.

## Fixed coverage and failure behavior

The inventory is eight common modules, Binding and Checkpoints, 30 segments, Accepted, ExpectedTypes and SegmentAxioms: 43 strict compiles and 43 actual target-only native checker replays, plus one exact version gate, for 87 proof-tool commands. Module names and complete ordered inventory are fixed. The two disjoint segment lanes split at 15; final modules wait for both lanes.

The 39 named reports are three inherited PackedWorklist names, six original/literal contract names and checked000 through checked029. The parser requires exact order and count, rejects missing, duplicate or unexpected names and unparsed text, and permits only propext, Classical.choice and Quot.sound. All other compiler output and all compiler stderr must be empty. Native replay output must equal `replaying Module\n`, with empty stderr.

The isolated object root starts empty. Source digests are checked before/after compilation and at completion; object digests are checked around replay and at completion. Every non-core import must already be staged. Limits remain 1,800 MiB Lean heap, 2,200 MiB process-group RSS, 300 seconds per command, 2,400 seconds per driver and 45 minutes per job, with at most two one-thread segment children. Locked atomic receipts and failure cleanup are retained. Acceptance requires every actual gate and named report; partial completion cannot pass. Export/upload steps preserve both success and failure streams.

The syntax receipt records native Python AST and YAML/schema exit 0 on these exact hashes. I inspected that receipt and did not launch a duplicate numerical Lean run. Independent work here consists of source retrieval, hashing, exact comparison, literal/cursor/assembly parsing and control review.

Actual target-only replay does not use `--fresh`; every non-core dependency must be separately rebuilt and replayed in the same run. This static review establishes no numerical row acceptance, registered H3 assembly, root theorem, official stock result or upstream publication.
