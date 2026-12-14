# Verified generic certificate semantics over 14 coordinates

Session: `sess-20261214-0603-1a4f`

All six owned generic sources passed without a proof-script change:

- `E128Session1a4f.CompactSelection`
- `E128Session1a4f.Compact.Algebra`
- `E128Session1a4f.Compact.Capacity`
- `E128Session1a4f.Compact.Half`
- `E128Session1a4f.Compact.Certificate`
- `E128Session1a4f.Compact.Tree`

The independently written `expected.lean` expands the final real statement into
ordinary sums over `Fin 14`, the exact row inequalities, coordinatewise
domination, half-mass, and ordered edge energy at most mass squared divided by 25.
The complete checked-tree hypothesis remains explicit. This is generic semantics
for a certificate, not a checked concrete D0 certificate or registered root proof.

## Observed verification

`attempt01/verdict.json` records `status: passed`, source revision
`c8c270ec9033ff9da0969d18e59c65a0942a7729`, and exact source/object hashes.
The run started at `2026-12-14T06:19:46.133665+00:00` and completed at
`2026-12-14T06:20:57.349114+00:00`.

Each of the six modules and the independent contract underwent:

```text
lean -j1 -DElab.async=false -DwarningAsError=true -o MODULE.olean MODULE.lean
leanchecker --verbose MODULE
```

All seven strict compilations and seven fresh kernel replays exited 0. The final
separate import process printed axioms for weighted selection, dual soundness,
half capacity, leaf soundness, tree soundness, and the literal type contract.
Every report contains exactly the subset allowed by the upstream project:
`propext`, `Classical.choice`, and `Quot.sound`. Sources contain no proof holes,
custom axioms, native evaluation, or unsafe declarations.

Lean is the complete release 4.33.1, compiler commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Formal Conjectures is
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib is
`0df444a360eaa60ab8c11dca51a86af692955474`.
`environment-audit.json` binds the compiler/shared libraries and selected base
import objects, checks the manifest/toolchain against the committed FC bytes,
and verifies all nine dependency revisions with clean tracked source trees.

`source-adaptation-review.json` verifies that all six sources are exactly the
previously accepted 82f0 versions after namespace changes, dimension 13 to 14,
the explicit narrower Mathlib imports, and provenance/comment changes.
No proof-script repair was needed. The reference is accepted tree run
`48919179468`, source `8741c5cd2cdbbf5ac54ab8ef3ef84646c37d9437`.

## Reproduce and reuse

With the runtime prepared, replay into a fresh directory:

```bash
python verification/erdos128/session-1a4f/verification/generic/check.py \
  --repository . \
  --environment /workspace/scratch/e2a002fcc624/runtime/local-env.json \
  --output verification/erdos128/session-1a4f/verification/generic/attempt02
```

Every attempted command has its own raw stdout/stderr and an exit/time record in
`attempt01/commands.json`. The exact executed Python driver and literal contract
are preserved there. Local generated objects are ignored by Git; their hashes
and exact source snapshots remain in the receipt.

For subsequent local certificate modules, put this directory first in `LEAN_PATH`:

```text
/workspace/scratch/e2a002fcc624/math-work/verification/erdos128/session-1a4f/verification/generic/attempt01/objects
```

No commit, push, workflow activation, or upstream submission was made by this
verification subtask.
