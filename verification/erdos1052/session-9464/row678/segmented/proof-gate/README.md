# Source-bound native gate for segmented row678

Session: sess-20261214-0558-9464. Scope: the single owned original row678.
This gate is separate from untrusted witness generation and from the failed
whole-streamed decision. It does not generate cursor or segment implementations.

## Preparation after source publication

First authenticate the hosted generator output and commit every exact emitted
source under lemmas/E1052Session9464/Row678/Segmented/. Also commit the original
row678-cursors.json and row678-generated-manifest.json under the owned segmented
verification directory. Keep their raw bytes unchanged.

Then run the preparation tool against exact immutable commits:

    python build_manifest.py --repository REPOSITORY --source-head SOURCE_COMMIT --gate-head GATE_COMMIT --generation-manifest COMMITTED_MANIFEST_PATH --witness COMMITTED_CURSOR_PATH --out FRESH_OUTPUT

SOURCE_COMMIT must contain all generated proof sources and both raw generation
files. GATE_COMMIT must contain this reviewed verify.py and prepared-workflow.yml.
The builder reads Git objects, checks every emitted-source digest and the three
frozen dependencies, and creates the source manifest, literal Contract.lean,
hash-pinned launch.json and preparation receipt. It copies the separately
authored original-type contract verbatim before adding only named axiom reports.
It runs no Lean and writes no cursor or segment proof implementations.

Commit all prepared outputs under this proof-gate directory before execution.
The generated launch is disabled by default. The coordinator can enable the
reviewed launch and copy prepared-workflow.yml to
.github/workflows/e1052-row678-segmented-proof-9464.yml as the final activation.
No active workflow, launch, row proof or acceptance is supplied by this draft.

## Exact verification closure

For N successful generated segments, the source closure is exactly:
PureNumericDefault; unchanged lemmas.H3ResidualF2f3.Composition and
lemmas.H3SegmentedF2f3.Adapter; row Cursors; every Segment000 through
Segment(N-1); row Final; and the separate literal Contract.
The gate checks all N+6 modules by strict source compilation and independent
native replay, without importing the failed direct-streaming Final.lean.

The expected report set has N+23 recursive axiom reports:
11 Composition,3 Adapter,2 cursor binding facts,N segment equalities,
4 Final facts and3 independent exact original contracts.
Every report must occur and use only propext,Classical.choice,Quot.sound.
The three literal endpoints remain the original position, accepted test and
semantic closure for sixHoles/base3593/index8 with the immutable certificate.

## Fixed controls

Compilation explicitly includes --trust=0, -j1, -M2800, -s65536,
-DElab.async=false and -DwarningAsError=true. Ordinary source compiler streams
must be empty; the contract may print only the required informational audit
reports. Every module then receives leanchecker -v replay with a required
module-specific replay marker.

Bounds are unchanged: one thread,2800MiB Lean heap,3500MiB sampled process RSS,
300seconds per command,1000seconds total runner budget and20minutes workflow.
The immutable historical downloader and bounded-command helper authenticate
Lean4.33.1/compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
This Init-only closure loads no Mathlib and issues no stock-checker verdict.

Every source, generation input, original reference, independent template,
manifest, runner, workflow and launch is checked against committed Git bytes,
retained in the result, and rehashed after execution. The full command streams,
native objects and receipts remain available even on failure.
Any source, resource, axiom, compiler or kernel failure leaves row_accepted
false. Only a completely successful fresh run may add packet678.
