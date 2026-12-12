# E107 complete canonical packet candidates

Session `sess-20261211-2248-l8f5` owns only the canonical interface and
packaging work recorded in the shared ledger. All original mathematical,
solver, certificate and research-assembly authors retain their credit.

The actual packet has **52 Lean files: 36 proofs and 16 reductions including
the root**, totaling **17,205,182 bytes**. Its largest file is **493,034 bytes**,
below the unchanged 524,288-byte cap. The four original root hypotheses
remain exactly the ranges `[0,256)`, `[256,512)`, `[512,768)`, and `[768,990)`.
The full packet uses a distinct R2 under each root hypothesis; it leaves the
separately frozen sample21/rest prototype unchanged.

**These files are unverified Lean candidates.** All 52 passed the actual
unchanged Python linter and an independent source/tree audit. Neither is a
Lean proof, a stock acceptance, a registered theorem, or a publication.
The full-packet manifest SHA256 is
`e918804698ee0f23113afeccbf1171647097d1393b00fa038b36c234ba504a17`.
Detailed independent evidence is in the adjacent `packet-review/` directory.

## Exact data preparation

`extract_and_replay.py` authenticates the immutable original sources and
replays the direct and subset-unit A639 traces diagnostically in Python.
For the latter it maps each original unit-parent position to the matching
literal among the target's exact fourteen units. Predicted clauses stay
unchanged. Unused original base positions, if referenced, map to a bounded
future tautology; every generated step is independently replayed and will
still require a genuine Lean check. Overlapping original support templates
are recorded, not silently counted as distinct cases.

The adjacent `packet-copy/` converter expands the 33 original Base91
packets and the explicit orientation/pivot encoding of case373. It compares
each original cut with the canonical automatic combination before retaining
the shorter encoding. All 24 predicted chunks and 47 block boundaries of
373 stay unchanged. Its final empty-clause id remains11050.

The final selection explicitly prefers the original Copy33 conversions on
the three overlaps60,63,905. A separate replay over the selected data checks
**990 distinct cases and 64,335 words**. The generator emits2603 actual
`trace_extend` applications, each with a new `decide +kernel` obligation.
Every leaf ends with `trace_finalize`; no external computation substitutes
for any of these Lean obligations.

`generate_full_packet.py` chooses adjacent source-size-bounded intervals,
creates the actual reducer tree and certificate leaves, and writes exact
per-file hashes and per-case provenance. Every one of the51 child obligations
has exactly one provider. The complete native verification remains pending.

## Reproduction

The large intermediate trace JSON is reproducible and intentionally not
duplicated in this commit. Every original source has an immutable Git path,
commit, SHA256, Git blob and size in `inputs.json`, `reference-manifest.json`
or the converter provenance. The new Lean files themselves are committed
under `lemmas/E107CanonicalL8f5/full-candidate/`.

After fetching the packet commit into an existing math-work clone, run:

```bash
python verification/e107-reduced-9538/session-l8f5/canonical/packet/reproduce_packet.py \
  --repository /path/to/math-work \
  --packet-ref EXACT_PACKET_COMMIT \
  --stage /path/to/empty-reproduction-directory
```

The orchestrator materializes only the pinned original files and owned
scripts into the empty stage. It reruns both conversions and generation,
then requires the whole manifest and all52 Lean files to match committed
bytes exactly. It uses Python and Git only and reports no Lean acceptance.
The orchestrator itself has a syntax check; an end-to-end reproduction in a
second directory has not been run in the constrained local workspace.

The separate hosted gate uses genuine upstream canonical/Mathlib imports,
unchanged stock options and statement guards, plus actual independent
kernel replay. Its actual results must be authenticated before publication.
