# Original Erdős 1052 packet row 634: ordinary 2833

Session: `sess-20261214-0600-3beb`.
Ownership was established by parent claim commit
`e868b5691e0a473618f1ca14c04d3ec138c349d9` for rows 631, 634, and 640.
This directory concerns row 634 only.

## Scope and provenance

The target is the original packet module `CellOrdinary2833.lean`, ordinary
row index 7, base 2833, exponent 53, with the unchanged original certificate.
The source is pinned to commit
`61fa3e91347285df3e135ed9ecc204f34b9a0f56`, Git blob
`7da61816dedeaadf3d597d7e2f3e22cab8b74160`. Its exact 1011 bytes are saved as
`original-source.lean`, SHA-256
`94cea6687c46b6e8081f657ebfbd3653497f631618d31962afc089fb5a9b13ba`.

The original search, certificates, and semantic development remain credited
to Witeg, d425, 324f, ced9, and the inherited contributors. The unchanged
residual composition and cached adapter are credited to
`sess-20261211-2242-f2f3`. This session supplies literal checkpoints and
small kernel proofs for this existing row.

The three original theorem names and propositions are retained:

- `E1052H3Ced9.Remaining.Ordinary2833.position`: row and certificate position.
- `E1052H3Ced9.Remaining.Ordinary2833.accepted`: the original `test` returns
  `true` for the original ordinary-2833 certificate.
- `E1052H3Ced9.Remaining.Ordinary2833.closed`: the original
  `(searchMode 2833 53 .ordinary).unresolved` is zero.

`signature-comparison.json` records equality of each proposition with the
pinned source after removing whitespace. A separately authored, fully
qualified Lean contract audit is the final type gate. This is a component
of the original H3 packet, not completion of H3 or of Erdős 1052.

## Proof construction

The original certificate expands into 625 original decoder actions. The
untrusted witness generator materializes 21 literal cursors delimiting
20 segments of at most 32 actions. `Data.lean` contains the unchanged
certificate, the literal cursors, and a definition using the original
residual decoder. `Initial.lean` proves the original expansion equals the
initial cursor code.

Every `SegmentNNN.lean` proves its complete start/end cursor equality using
`decide +kernel`, through the unchanged `checkSegment` and `cachedAdvance`
interfaces. The adapter's proved preservation theorem turns this equality
into an equality of original decoder residuals. `Assembly.lean` composes
these equalities and ends at the literal cursor `([], 0)`.

The final success therefore requires empty pending work and zero remaining
code. Exhausting a segment's 32-action budget is not a success condition;
remaining work is carried to the next fully checked cursor. The final
original test is obtained using `test_of_residual`, with all four original
configuration obligations discharged by the kernel. The original semantic
closure follows from the original `single` theorem.

The generator output is only witness data. Its execution is not a proof
gate. The source files contain no `sorry`, `admit`, `native_decide`, custom
axiom, unsafe proof wrapper, or changed original hypothesis.

## Evidence and checking

- `generated-manifest.json` is the immutable **generation-stage** snapshot;
  its `UNVERIFIED_GENERATED_CANDIDATES` label is intentional. Later receipts
  establish acceptance without rewriting that historical snapshot.
- `generate32/` binds the witness-generator command, output, and resource
  limits. The output SHA-256 is
  `bcd22ce2da14cb8344826c8629711e276d2f967774efd03e8f628206e421429a`.
- `compile32/` contains immutable per-command reservations, stdout, stderr,
  and receipts. Each successful source compile uses Lean 4.33.1,
  `-j1 -M3500 -DwarningAsError=true`, a 300-second process deadline, a
  3500-MiB RSS watchdog, and the shared heavy-process lock.
- `Contracts.lean` records applications at all three original types and
  their axiom queries. The parent designated the independently authored,
  fully qualified audit as the authoritative gate and requested skipping
  this redundant local command. `compile32/contracts.reservation.json`
  explicitly records `SKIPPED_NO_LEAN_RUN`; it is not a Lean acceptance
  receipt. The existing batch will refuse that reserved prefix after
  completing Assembly, without running or changing this helper source.
- On complete strict compilation, `compile32/source-objects.json` binds
  each source and compiled object by SHA-256.
- The independent final gate is run by `/root/lean_setup`, including
  explicit root-qualified type applications and a fresh independent
  `leanchecker --fresh -v lemmas.E1052Session3beb.Row634.Assembly` replay.

The first `compile32/segment000` attempt failed before proving anything
because Lean resolved the `lemmas` prefix to the runtime import root but
`Data.olean` had initially been placed in the source root. The verified
Data object was copied unchanged to the runtime module directory. The
successful retry is `compile32/segment000-runtime`; the original failed
receipt remains preserved. All subsequent compiled objects use the same
runtime import root. This was an import routing failure, not rejection of
a mathematical claim.

## Reproduction

Use the original, hash-bound `PureNumericDefault` foundation and unchanged
`H3ResidualF2f3.Composition` and `H3SegmentedF2f3.Adapter`. Place all
compiled `lemmas.*` modules under one import root. Compile this row in
dependency order: `Data`, `Initial`, `Segment000` through `Segment019`,
then `Assembly`, then the independent fully qualified contract audit. The
exact commands and import path are recorded in the per-command receipts.
Use the shared bounded runner with a fresh log prefix for every command;
never overwrite a failed log.

## Current verdict

Strict component compilation is in progress. This document does not yet
claim the final exact-type, axiom, or fresh-kernel acceptance gates passed.
Those verdicts must be bound to their completed receipts before the row is
marked proved.
