# Exact Erdős 595 reformulations: pinned native replay

This packet checks 18 ordinary Lean modules and 57 explicit axiom reports in one build. It is **prepared for replay**, not a successful native receipt or a solution to Erdős 595. Supplements from Lean 4.37 are independent evidence. The proof sources shipped in the evidence checkout have not been flattened and their imports are not substituted.

The targets include the exact history-game/original equivalence, the two-link atlas equivalence, the two triangle-partition equivalences, the verified consequences for regressive kernels, the sharp prescribed-history/list extension, the same-horizon fixed-play criterion, and hereditary row sensitivity. `OnlineHistories.lean` imports the original `FormalConjectures.ErdosProblems.«595»` directly. The latter source is SHA-256 `13814bad4208c5dc2b05da99f36a5ec59c088198bf0e280657d05f61407f7f8a`. The canonical checker builds it from the real formal checkout and records the compiled object's SHA-256.

## Replay with no download

Place the following local, already available repositories at the indicated directories. Use a *separate* checkout of this verification packet to run its launcher; the evidence checkout itself must be the frozen proof revision.

| Directory inside `job/` | Repository | Exact commit |
|---|---|---|
| `evidence` | tharunekam/math-work | `7a201f2493d6bc15d7b9dadaaf1d17912e04aa6b` |
| `canonical` | lefttosolve2/open-math-agents | `f3d9fe87a52ced8cdea062c2e1f9ffda7214fc4b` |
| `formal` | google-deepmind/formal-conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |

Use the official Lean 4.33.1 compiler (`lean --githash` = `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Lake on PATH. The `formal` checkout must have every dependency at its locked revision and the normal preloaded Mathlib build cache, as when preparing it once with `lake exe cache get`. Its Mathlib source revision is `0df444a360eaa60ab8c11dca51a86af692955474`. These dependencies and the Lean distribution must already be installed to replay offline. All proof source, declaration, package, compiler and statement checks run again. The packet does not claim to rebuild all of Mathlib from source.

From this packet directory, with no preexisting `job/receipts` or `job/formal/.lake/build/lib/lean/W868Draft`:

```sh
python3 -u replay.py /absolute/path/to/job
```

With network access and a fresh locked formal checkout, opt in to the normal download step by appending `--fetch-mathlib-cache`. The inactive `hosted.workflow-template.yml` documents the complete hosted recipe; committing it here does not schedule any run.

The runner reuses the SHA-bound canonical checker, staging each original file at its ordinary `W868Draft` path. By default it disables the cache-download command; it also qualifies the three in-namespace `#print axioms` command names in one exact, SHA-bound `RootedAtlas.lean` input when parsing the expected reports. No proof text, imports, theorem statements, accepted axioms, compiler switches, validation predicates or diagnostics are altered. Both the original and effective checker digests are recorded. Pass requires the official exit code zero for every module, the exact 57 expected axiom reports, no unexpected output or unapproved axiom, byte-identical staged sources and fresh compiled objects. Consult `job/receipts/summary.json`, the per-module stdout and JSON, and `job/receipts/launcher.json` after an actual run.
