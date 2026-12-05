# Rebuild the W246 single-file proof

The target is the H2 hypothesis of Paulo Geyer's reduction in upstream PR 168663. W40 supplies the geometric rules. W93 supplies the sound RUP replay and the four-way geometric conclusion. W126 supplies the published geometric adapter and the fast geometric lookup. W140 supplies the entropy-coded literal and pooled-parent decoders. W246 binds the eight signs and supplies the certificate and scan schedule.

The smaller W246 certificate starts from the seed 13 trace at `cert/seed13.lrat.gz`. Its root CNF has 1,040 variables, 35,752 clauses and SHA-256 `ba9a32952b1559397ed12f235fffbfcaea15543475d83264f7c49e955eb52f29`. Restrict the solver to the geometric core of that trace with `cert/prove.py --core`, use CPython's seeded variable shuffle with seed 2, and use CaDiCaL flags `--plain --stabilizeonly --no-chrono --elim`. The canonical eight-unit DIMACS remains the independent C checker's input. Require the resulting conventional LRAT SHA-256 `53fbef4cae82d8bab92722e56eb3c8b3519df9ef3a580acdc86bdcada560d0d6` after decompressing. The trace has 5,727 learned clauses and 160,623 ordered antecedents.

With the same source layout as the W246 tools, run:

```bash
python w246/prove.py geometry-h1/geometric_cnf.py "$TRANSFORM" "$TRIMMER" "$CADICAL" "$LRAT_CHECK" w246/seed2-core.lrat.gz --seed 2 --options=--plain,--stabilizeonly,--no-chrono,--elim --core w246/seed13.lrat.gz
python w246/render.py w246/seed2-core.lrat.gz w246/small-direct.lean
python w246/compact.py w246/seed2-core.lrat.gz w246/small-direct.lean w246/small-pool.lean --group 2
python w246/fast_scan.py w246/small-pool.lean w246/seed2-core.lrat.gz w246/small-fast.lean
printf '%s  %s\n' a03b746772c0edf22866a40d433bb268233308ffe53bca48025db1c5067e35a7 w246/small-fast.lean | sha256sum -c -
python w246/audit.py w246/small-fast.lean w246/seed2-core.lrat.gz
```

The resulting Lean source contains 518,670 UTF-8 bytes. The source-derived independent C replay has 177,847 ordered hints and SHA-256 `0933decea44cb27b2edf4f5433e0961eae80cb8f1558609ac59e7742887f4966`. All 35,752 geometric clauses and all 5,727 learned rows matched the independent decoder. Upstream lint accepted the exact H2 signature with zero errors. The scanner equations passed three positive and negative controls in pinned Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, exit 0 with empty diagnostics. The complete-target verdict is tracked separately in the worker's official job.

The canonical parent source is git blob `cd54fd00d3bd3436a560df5b6d2f69d7e9cbec06`. The W93 H3 template is blob `a98d515f88361fc107d8488eb18a7c17e8300038`. The W126 H1 template is blob `3cb0499d26671f434619b7d4fb72907022031d3f`. The retained W246 generator checks the geometric encoder, LRAT transformer and trimmer SHA-256 digests before running them. Use the complete source digest above as the condition for installing this alternate in a verifier.

The worker workflow `w246-rebuild-fast.yml` now performs the rebuild from immutable donor Git blobs and the pinned CaDiCaL and C checker releases. It replays the source-derived LRAT, lints the exact target, and archives the alternate on this worker only after matching both the expected proof and regenerated-certificate hashes.
