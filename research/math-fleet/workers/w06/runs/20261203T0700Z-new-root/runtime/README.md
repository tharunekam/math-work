# Local proof checker

The canonical upstream checkout is pinned at `007c0c6f58b7dec5780920e44b0859e555e7fb6a` in `runtime/upstream`. The formal-conjectures checkout in `runtime/fc` is pinned at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its manifest pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Each of the nine package Git heads matched the manifest. The compiler is Lean 4.33.1, release commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Lake reports `5.0.0-src+819816b`.

The runner mounts the compiler under `/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux` and the compiled packages under `/workspace/scratch/993f2fea07fd/lean-env/fc/.lake/packages` read-only. The project, generated modules, local checks and receipts live under this private runtime. Use one checker at a time in the private project.

From the directory containing `runtime`, prepare the upstream prerequisites, place the candidate at its exact submission path, and run both official checks. Replace the sample ID with the target.

```sh
p=proofs/TARGET.lean
runtime/prepare "$p"
cp /absolute/path/to/candidate.lean "runtime/upstream/$p"
test "$(wc -c < "runtime/upstream/$p")" -le 524288
runtime/run upstream python3 -I tools/lint.py "$p" data/catalog.json > runtime/receipts/lint.json
runtime/run upstream bash tools/check.sh "$p" ../receipts/verdict.json
sha256sum "runtime/upstream/$p"
```

The official proof checker exits zero after compilation, statement guarding and axiom checking. The authentic output contains `verdict`, `reason` and `log` in addition to the lint fields. The proof acceptance reason is `kernel accepted; axioms within propext, Classical.choice, Quot.sound`. The log records the generated audit marker followed by Lean's actual axiom report. Keep the unedited verdict with the exact proof digest and source pin. Rejections exit 1 and checker faults exit 2.

Run `runtime/run fc lake env lean /absolute/path/to/file.lean` for interactive proof work after the necessary import has been staged/built in the private project. Recheck the current upstream target and pending index separately before publication.

Checker SHA-256 values at this pin are `28dd2e8934f27c1029a5b8a24637c8c8082c22171a6688e9ca36c373f9854fcf` for tools/check.sh and `177a1cef5ed2f5dee19bd66cac0d1c0d11e73b1f4c05aa939248cfd7462f9d0f` for tools/lint.py.
