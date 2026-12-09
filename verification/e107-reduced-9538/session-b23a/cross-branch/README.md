# Erdős 107 H2 mixed-quartet assembly

This handoff reconstructs a candidate for the registered terminal H2 step. It combines sixteen earlier proof sources with the geometry bridge from the frozen V6 candidate. The source audit covers all 512 assignments to the nine remaining Boolean signs in the mixed-quartet case. Each assignment belongs to exactly one of the sixteen regions. The two Dzako regions use four resolution streams, each independently replayed to the empty clause in Python. A full Lean replay of the assembled declaration at the registered type remains pending.

## Pinned inputs

[sources.json](sources.json) identifies the author, repository, immutable commit, path, byte count, Git blob ID and SHA-256 for each region. [materialize.py](materialize.py) verifies the source bytes and records the hashes of all 25 generated Lean modules. Its geometry input is the prefix of V6 through `end OMA.E107ReachBridge`, from Git blob `c9d12311698561220a7a5b603fd4a07b77350d93` at math-work commit `4bad743801321f5359f9486352567862126fe4e4`.

| Dependency | Revision used for reproduction |
| --- | --- |
| lefttosolve2/open-math-agents | `5a8e93d2a477dbc9d962363a962e6fdd58a4206e` |
| google-deepmind/formal-conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Lean 4.33.1 | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |

## Reproduce the submission-size rejection

Run from the math-work branch root. Set `OMA` to an absolute path to a disposable upstream checkout at the revision above, with its tools, catalogue and reductions available. The script writes a candidate into its `proofs/` directory.

```bash
base="$PWD/verification/e107-reduced-9538/session-b23a/cross-branch"
leaf=Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2
scratch=$(mktemp -d)
python3 -I "$base/materialize.py" "$scratch/modules"
python3 -I "$base/flatten.py" "$scratch/modules" "$OMA/proofs/$leaf.lean"
(cd "$OMA" && python3 -I tools/lint.py "proofs/$leaf.lean" data/catalog.json)
```

The recorded single-file rendering is **6,868,624 bytes** with SHA-256 `809100e087d182c837b2c99dcba5aeac921c422764eedd27f6544ab2d13ef987`. The stock linter exited 1 with one error, `file larger than 512 KiB`. The limit is 524,288 bytes. The earlier V6 file is a separate artifact. Its stock checker recorded `timeout: over 30 minutes`. [Single-file lint receipt](single-file-lint.json)

## Replay the modular candidate

Use a fresh, dedicated Formal Conjectures checkout at the revision above and set `FORMAL` to its absolute path. Put the pinned Lean and Lake on PATH. The runner adds the parent libraries to this checkout's Lake configuration. Continue in the same shell.

```bash
(cd "$FORMAL" && lake exe cache get Mathlib)
frozen="$PWD/verification/e107-reduced-9538/final-candidate/proofs/$leaf.lean"
python3 -I "$base/verify_assembly.py" \
  --package "$scratch/modules" --original "$frozen" \
  --upstream "$OMA" --formal "$FORMAL" --work "$scratch/build" \
  --evidence "$scratch/results" --workers 2
```

The runner stages six exact parent reductions, elaborates and replays each assembly module with `leanchecker`, then uses a fresh importing file to check `OMA.solution` against the root-qualified registered H2 type. It checks the transitive axiom report against `propext`, `Classical.choice` and `Quot.sound`. Inspect `$scratch/results/verdict.json` alongside the raw compiler logs, exit codes and hashes. A passing modular verdict would establish this registered step. A submission still needs to satisfy the upstream single-file gate.
