# Independent review of the exact row691 proof gate

Session: `sess-20261214-0603-a4gm`.

## Review result and scope

Static review passes for inactive controls `6edc090942a8915874f8db50581ad2d1395cd464` and immutable proof candidate `50871ae385811b35a0f5785ba540f3d429029110`. This review does not assert that the candidate has compiled or that row691 is accepted. The actual CI receipt must establish those results.

I independently retrieved and SHA-256/byte-checked every one of the 40 manifest proof sources and all four evidence inputs against their pinned original, candidate or control commits. Original source and literal-table checks are recorded separately in `verification/erdos1052/session-a4gm/row691/independent/preflight.json` and `verification/erdos1052/session-a4gm/row691/independent/preflight.md`.

## Control bindings

| Control | SHA-256 |
| --- | --- |
| verify.py | `c71670285c9f8e82457695c059f9bfd1040919f52d431831dce4dcada0c10e0c` |
| manifest.json | `32e92c05470f9a31ecfa6132438cebca11b5302624f13714cd41be900c90ddd5` |
| inactive launch.json | `c8e5a89a122a55ca35e8440aeaccb82811a7b351b054441d7f7b77ce0ff3835b` |
| SegmentAxioms.lean | `661deb59d11a7311f4946bdb1dc18215dfe1d1e118ceb1d37001bf1dd7ce771d` |
| workflow | `beeb73ef8ee123545249c0f177c5e7fff300f8b8416f530394cfb6facb9beef8` |

The old successful row696 driver is SHA-256 `190de281203235d39692756988442d96afa5d93536c4215aead93f5d2f1961c0`. Applying the documented row-name and 25 exact substitutions reproduces this new driver byte for byte. I executed that comparison independently, using the actual fetched old and new sources. Compiler/checker invocations, resource handling, source/object hashing, axiom parsing, locking, output checks and failure preservation are unchanged. The changes fix the actual row identity, source hashes, counts, complete fuel partition and division of 27 segments between the same two workers.

The workflow pins candidate `50871ae385811b35a0f5785ba540f3d429029110`, original source `61fa3e91347285df3e135ed9ecc204f34b9a0f56`, the exact control event commit, checkout action `11d5960a326750d5838078e36cf38b85af677262`, and upload action `ea165f8d65b6e75b540449e92b4886f43607fa02`. Sparse inputs include the unchanged generic Row696 composition and the old checker-provenance file. Permissions remain contents-read; credentials are not persisted. The review branch does not match the push filter and the reviewed launch file is disabled.

## Original row and complete cursor chain

The original packet index is 691, ordinary index 581, base 18341 and cut exponent 52. Configuration exponent 53 and initial depth 55 are preserved. The original certificate source SHA-256 is `366948b7e52f85d077834a5e66fa59f999eca8da3108d766be488fb336413fe3`; the unchanged original verifier is `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c`.

I parsed all 28 generated cursor literals with an independent exact grammar, retaining every depth, option value, state lower bound, ordered tag list, fraction numerator and denominator, pending-list order and packed word. Initial cursor c000 matches the original start and the original certificate shifted by seven. Each packed-word suffix agrees with independently applying the packed instruction shifts for the recorded fuel. Cursor metadata agrees with the literal fields, remaining packed-instruction counts and cumulative fuel.

The fixed partition is 22×32+20+4×1 = 728 actions. At c023, all 724 encoded instructions have been consumed, but four states remain with word zero. Four separate one-action edges remove those states, ending at c027 = ([],0). No zero-word edge is omitted. Checkpoints source SHA-256 is `568f3fa3b26c77d261492c2f8580d35a621064697c21dc308fa0942f8ee766b2`; metadata SHA-256 is `c24e0a3c3c66d4e51a02dcf36e2d87a4a52622fde3226be1e1af15fa06b50e4b`.

Every Seg000 through Seg026 statement checks the exact full-field predecessor and successor, original filter, base 18341, configuration exponent 53, ordinary mode and cutoff `2 ^ 52`. Every proof uses kernel decision. Static inspection of Accepted found exactly 27 segment imports, 27 correctly indexed edge extractions and 26 correctly linked cumulative-fuel joins. The exact original acceptance bridge retains all four guards, and closure uses the unchanged original `WitegNumericInstructions.single`.

The composition helper remains `lemmas.E1052SessionA4gm.Row696.Composition`, SHA-256 `24c0a6d75d4f36d42d2f169f17c3273783e1bbaf1d55c0a9a814f7cd3cff29e5`. The candidate explicitly qualifies that existing namespace; there is no replacement Row691 composition module.

ExpectedTypes SHA-256 `9b3bee62ce51968467c2d731a763e013ea984c1401e14374c19a240e5bc27bae` matches my independent adaptation of the previous literal-contract template exactly. It repeats the full original cell literal in the original table-position and original Boolean-test statements. Its semantic statement is exactly `(WitegForest.searchMode 18341 53 WitegForest.Mode.ordinary).unresolved = 0`, with no extra hypotheses.

These cursor and source checks validate bindings and structure. Generated endpoints remain witnesses until the kernel checks each numerical edge.

## Fixed proof inventory and acceptance gate

The exact 40-module ordered inventory contains eight common modules, Binding and Checkpoints, 27 edge modules, Accepted, ExpectedTypes and SegmentAxioms. It requires 40 strict compiler runs, 40 independently executed target-only native checker runs and one exact Lean version check: 81 proof-tool gates. Final labels, counts and per-module status flags are checked explicitly; partial execution cannot satisfy acceptance.

The 36 named reports are the three exact inherited PackedWorklist names, six original-row/literal-contract names, and checked000 through checked026. The unchanged strict parser rejects reordered, missing, duplicate or unexpected report names; unparsed text; duplicate axiom names; and every axiom outside propext, Classical.choice and Quot.sound. All other compiler stdout and all compiler stderr must be empty. Native replay stdout must be exactly `replaying Module\n`, with empty stderr.

The authenticated Lean 4.33.1 archive, absolute compiler/checker binaries and version commit are unchanged. The source staging root must be empty. Every non-core import must be a previously staged manifest module; all source hashes are checked before and after compilation and at completion, and every native object is checked around its replay and at completion.

The limits remain 1,800 MiB Lean heap, 2,200 MiB process-group RSS, 300 seconds per command, 2,400 seconds for the driver and 45 minutes for the job. At most two one-thread segment children run concurrently, each lane performing compile then replay sequentially. Common and final modules run sequentially. Existing shared-record locks and atomic receipt writes are retained.

Successful acceptance additionally requires all real proof-tool commands to exit 0 with passed status. Failure, timeout, cancellation and interruption handling, raw stdout/stderr preservation, source/object snapshots and RSS metadata remain intact. Export/upload steps run even after failure.

## Validation limits

The published syntax receipt records actual Python AST and YAML/schema checks with exit 0 on these exact control hashes. I inspected that receipt; it is syntax evidence, not a Lean proof run. My review executed independent JavaScript parsing, hashing and source comparisons, with no duplicate numerical Lean execution.

Some manifest entries omit the optional Git-blob field. Their immutable commit, full SHA-256 and byte length are still bound and independently matched to fetched source bytes; no missing SHA-256 or byte-length check was accepted. An initial review helper's unconditional optional-blob comparison was corrected accordingly, without changing any source or CI gate.

Target-only native replay does not use `--fresh`. The intended guarantee is that every non-core dependency is separately rebuilt and replayed in the same run. This gate is scoped to original row691. Official stock validation, registered H3 assembly, the root theorem and upstream publication remain outside this result.
