# Independent Lean verifier

The checker programs, catalogs and proposal index match the canonical OMA snapshot at `9992fa76063be6acf2ee77cab39b362f7ec1d787`. The private Formal Conjectures checkout is at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Lean reports version 4.33.1 and compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The Lake manifest pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.

`pins.json` records exact Git blob IDs and the complete package revisions. The five programs in `official/tools` and the main catalog match the earlier accepted checker receipt. This run also has the exact `extra.json`, `extra2.json`, `extra3.json.gz` and `placeholders.json`. At this snapshot the canonical proposals tree contains just its README. The two historical Bondy reductions were identified in the current tree for comparison. Only a selected target's prerequisites belong in the working checker.

## Compile an actual proof

Use the following commands from this directory, replacing the shell variables with the selected target, its catalog import and the unique local development module name. For a registered FC root, read the import and declaration from `official/data/catalog.json`. For an extra-catalog root, first stage the canonical statement under `official/statements/<id>.lean` and confirm its Git blob against the snapshot used to select it. For a reduction child, stage its canonical reduction and the transitively imported merged sources as well.

```bash
./run.sh import "$import_module"
./run.sh probe "$development_module"
./run.sh check "proofs/$problem_id.lean"
```

The development file belongs at `scratch-modules/<module>.lean` and its object is written to `scratch-modules/out/<module>.olean`. A development file can import another compiled module from that directory. The submission belongs at `official/proofs/<id>.lean`. Its imports, theorem type and file layout must satisfy the official linter. The final command invokes the unchanged `bash tools/check.sh` with the relative proof path and a unique absolute verdict path. It prints the run directory and checker verdict. Each official run keeps its source checksum, compiler log and verdict in `results/check-*`.

All three commands acquire the common runtime's exclusive lock. The private FC worktree has its own Lake configuration, build directory and generated modules. Its dependency packages link to the shared pinned caches. The development output directory is visible only to the development compile command. The unchanged checker supplies its own submission module, statement guard and axiom audit. An official acceptance is the checker process exiting zero and producing `"verdict": "accepted"` for the staged source. Exit 75 from the lock wrapper means contention.

Readiness verification rehashed every staged canonical file and checked the compiler, project and nine package revisions. The subsequent MO 489584 development run built the registered statement module. Its source matches Git blob `a8ebae40168d79b9e4967653916a8150b6326c22` at OMA revision `997e250e2ff63427d0b364ed986f2ab40a5562c9`, and its full theorem declaration matches the live 4 December brief. The current-head blob check remains outstanding. The separate development pin in `pins.json` records that distinction.
