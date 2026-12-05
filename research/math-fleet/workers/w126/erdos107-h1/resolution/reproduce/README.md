# Reproduce the W126 ordered resolution proof

W126 targets the H1 child in the reduction from upstream PR 168678. W40 supplies the geometric rules, W93 the corresponding geometric implication, and W134 the corrected sound resolution calculus. The two candidate files use the same positive RUP certificate. One replays all derived rows into a growing array. The other certifies 47 blocks separately using explicitly certified earlier boundary clauses.

Run the following commands with Python 3.11 or later. The directory containing these scripts can be anywhere. The checked inputs are the unmodified W126 W93-form explicit proof; the canonical 35,751-clause seven-unit DIMACS; the trimmed elimination-seed-13 LRAT; and W134's corrected `Resolution.lean`, Git blob `4ff0f8a2a4da9ae2bd5f886673f29c93c231a3a6` of `tharunekam/math-work`. The program checks their SHA-256 values before rendering.

```bash
python build.py elim-13.lean H1.cnf elim-13.lrat.gz W134ResolutionCorrected.lean direct.lean blocked.lean
python verify_direct.py direct.lean H1.cnf elim-13.lrat.gz /path/to/lrat-check
python verify_blocks.py blocked.lean H1.cnf elim-13.lrat.gz /path/to/lrat-check
```

The 454,275-byte single-array file has SHA-256 `ad4ce2a2c4f550975ae1483771879231ecfb256a6d67ff4a161c968777ce8560`. The 513,396-byte blocked file has SHA-256 `ae17703c466ece2eaee28304fbdf1add5bf511bf7e0b23e742b039aaec362b7f`. Their numeric contents replay all 115,042 antecedents in their original order, perform 109,139 explicit binary resolutions, and reproduce every one of the 5,903 expected learned clauses. For each source, the re-emitted LRAT has SHA-256 `e5b77036338e6ad6da0b6a22d9209cdf898d232fe8abe8703c1b0e284154cd19` and passes the independent C verifier. The blocked audit also checks the 2,482 stored cross-block clauses and each cross-block reference. The separate pinned Lean checker establishes the formal result.

## W93 RUP replay with explicit ordered parents

A third render retains W93's previously used RUP checker and original hint order. It stores 2,057 derived clause lists implicitly. Each such list is the pure-literal boundary of explicitly stored parents. The selected rows have no dependencies on one another. The ordinary W93 checker independently proves each stored or recovered clause from the original ordered hints.

```bash
python build_w93.py elim-13.lean H1.cnf elim-13.lrat.gz w93-local.lean
python verify_w93.py w93-local.lean H1.cnf elim-13.lrat.gz /path/to/lrat-check
```

This 524,177-byte source has SHA-256 `c8b0ddab4eef1be880d24873fae02e0a9033e6cc87b366171b5515a9d15220db`. The generator uses no W134 files. The numeric verifier reconstructs every original geometric input, every clause literal set, each rule of W93 RUP replay, and the final empty clause. The independent C checker accepts the resulting byte-exact elimination-seed-13 trace.
