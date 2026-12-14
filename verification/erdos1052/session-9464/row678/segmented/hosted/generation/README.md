# Exact row678 untrusted full-cursor generation

Session: `sess-20261214-0558-9464`. Owned scope: `h3_sixholes3593_row678_stream_9464`.

This prepared, disabled control packet generates witness data and Lean source obligations for original packet row678, sixHoles3593 at table index8. It does not prove or accept the row. The earlier streamed direct-decision pilot remains unchanged and failed at the kernel heap limit.

## Immutable inputs and execution

The generator, emitter and independent literal contract are pinned to source commit `f525aa19cd3f2e5da5f943462c1fb51cf4946d23`. The manifest also pins all three unchanged common dependency sources, the original cell as an uncompiled reference, and the original ownership claim. Actual event-head Git membership, Git blob identifiers, UTF-8 byte counts and SHA256 are checked and inputs are retained before and after execution.

The driver uses the immutable original installer and bounded runner from `8bb9f8242ea40b4aad37bc471d86e4b1268202b0`. It authenticates official standalone Lean4.33.1, compiles and independently replays the three common dependencies in a fresh native directory, then runs the pinned generator with the original cached evaluator. The Python emitter is actually parsed and must reject a malformed schema without producing outputs before generation starts.

Generation uses exactly 32 actions per segment, at most 256 segments, and must finish with the full cursor `([], 0)`. No previous row's action or segment count is assumed. The emitter validates every complete cursor representation, the exact initial state and certificate, the instruction suffixes and the terminal state. The driver independently verifies the complete emitted source set and every emitted digest. Generated source bytes remain uncompiled.

## Fixed limits and preserved evidence

Each command uses a 2800 MiB Lean heap, a 3500 MiB external RSS limit, a 300 second timeout and one Lean thread. The driver budget is 1000 seconds and the hosted job limit is 20 minutes. These are the existing row678 limits.

The result retains command arguments, full stdout/stderr, exit codes, resource records, source and input bytes, toolchain/native hashes, actual workflow/run/head identity, full cursor JSON, emitter manifest, and every generated source. The full artifact includes native objects; all other result files are exported in lossless 1-based base64 chunks marked `ROW678GEN9464_EXPORT`, each with byte count and SHA256.

A successful generation receipt always says `row_accepted=false`, `accepted_packet_indices=[]`, `generated_proofs_verified=false`, `whole_H3_proved=false`, and `stock_verdict=null`. Any exception or failed command produces a failure receipt and retains available evidence. Mathlib is not loaded; upstream pins are references only.

## Activation and next stage

This commit contains only an inert prepared workflow and `enabled=false`. Root reviews and activates the exact controls; source-only commits cannot trigger the dedicated workflow. Checkout and artifact actions are pinned, credentials are not persisted, and the workflow has read-only repository permission.

After authenticating the generated exports, root commits the exact sources to the manifest's `lemmas/` repository paths. A separate source-bound gate must compile and independently kernel-replay every committed cursor, segment and final proof plus the literal three-part original contract, with named allowed-axiom reports. Generation success provides no substitute for that gate.
