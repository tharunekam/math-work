# Reusing unsatisfiable geometric cubes

The fixed 8,779-row audited geometric table rules out 69 of the 279 distinct left or reflected-right cubes by themselves. Their union covers 1,174 of the original 1,899 pair roots. Allowing assumptions from both sides gives 228 inclusion-minimal cubes covering all 1,899 roots. CaDiCaL independently derives a RUP refutation for every listed cube. The complete set of 228 individually trimmed proofs uses 6,165,975 hints. These independent searches serve as diagnostics and further inputs.

Lean 4.33.1 independently proves 39 short implications against 66 genuine rows of the 8,779-row table. The 413 covered original pairs have one terminal world each in the previous splitting forest. Their checked connection to the geometric theorem uses the original pair records, both colors under reflection, the original geometric table audit, and the canonical four root hypotheses. The two Lean modules took 2.892 and 45.330 seconds. The geometric theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

## Reproduction

1. Extract `inputs.zip` into a working directory. The archive contains the packed clause table expanded into DIMACS, the original 1,899 roots, and the source left/right cubes. Compare the member hashes to `input-sha256.json`. Re-extracting the rows from the pinned original `Common.lean` uses `python extract_rows.py Common.lean rows.cnf`.
2. From this directory run `python check_sides.py WORK CADICAL`, then `python minimize.py WORK 0` and `python check_proofs.py WORK CADICAL`. The minimizer calls the local Z3 shared library. The independent proof pass uses CaDiCaL and excludes RAT steps while backward-trimming.
3. Run `python emit_lemmas.py WORK` and `python emit_binding.py WORK` to regenerate both Lean source files.
4. Run `python check_lean.py WORK DEPS --lean LEAN`. The dependency directory must contain the pinned `Common.olean` from the 381,314-byte source and the separately kernel-verified `RowAudit.olean`. The script checks both hashes and writes the two exact commands, source and object hashes, full standard output and exit codes.

The alternative 35,748-row full-geometry diagnostic has its numeric proof lengths in `full-geometry-core-proofs.json`. Its proofs are separate from the confirmed 8,779-row Lean results.
