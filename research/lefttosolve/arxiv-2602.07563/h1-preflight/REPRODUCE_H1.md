# Reproduce the H1 kernel checks

These checks concern the known matching recurrence (Theorem 8 of
[Wästlund's paper](https://arxiv.org/abs/2602.07563)) for the actual
exponential-board integral. They are not a solution of the all-rank
zero-free conjecture. The formal result has both a [modular proof](../lean/GhostH1Result.lean)
and a [single-file proof](../lean/GhostHOneStepCandidate.lean).

## Exact inputs

* Lean 4.33.1, compiler `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
* Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` in the formal-conjectures checkout
  `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The relevant build
  [workflow](https://github.com/tharunekam/math-work/blob/20c1ccaf31fade49eda4326b3d8231554e5d9e01/.github/workflows/w24-square-queue-check.yml)
  verifies the toolchain and package manifest before compiling.
* [Manifest of 97 source files](H1_BUNDLE_MANIFEST.json).
  The single-file SHA-256 is `35d8b376531a4647e7b3ef462df631d408a1e75c408e287acc0d040debb26463`.
  Its only import is Mathlib. The final theorem has no proof assumptions
  besides the board dimensions and the inequality on the complex argument.
* [Independent statement provenance](ORIGINAL_STATEMENT_PROVENANCE.json).
  The parent PR's H1 statement was matched literally, and the three
  definitions of the cost and integral were independently copied from
  the original catalog statement. The file's `physical_eq_catalog` proof
  is by definitional equality.

## Regenerate the source

From the problem directory (the directory containing `lean/` and
`h1-preflight/`), with Python 3:

```sh
work_dir="$(mktemp -d)"
python3 h1-preflight/bundle_h1.py --sources lean --out "$work_dir"
cmp "$work_dir/h1-standalone-candidate.lean" lean/GhostHOneStepCandidate.lean
cmp "$work_dir/H1_BUNDLE_MANIFEST.json" h1-preflight/H1_BUNDLE_MANIFEST.json
```

## Compile and audit the standalone proof

Use the pinned formal-conjectures checkout with its dependencies built.
Set `proof_dir` to the *absolute* path to the archived problem directory,
and run these commands in the formal-conjectures checkout:

```sh
set -eu
work_dir="$(mktemp -d)"
cp "$proof_dir/lean/GhostHOneStepCandidate.lean" "$work_dir/"
lake env lean --root="$work_dir" -o "$work_dir/GhostHOneStepCandidate.olean" "$work_dir/GhostHOneStepCandidate.lean"
cat > "$work_dir/AuditH1.lean" <<'LEAN'
import GhostHOneStepCandidate
#print axioms OMA.solution
LEAN
lake env sh -c 'LEAN_PATH="$1:${LEAN_PATH:-}" lean --root="$1" "$1/AuditH1.lean"' sh "$work_dir"
```

The [single-file Actions job](https://github.com/tharunekam/math-work/actions/runs/47331158310/job/145034831331)
compiled the same file, exited zero, and printed:

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Separately, the [modular job](https://github.com/tharunekam/math-work/actions/runs/47329583709/job/145029474844)
compiled all 97 named modules with `lean --root=... -o ...`. A single
driver imported all modules and ran one `#print axioms` per declaration;
all 390 distinct audits passed. The [full modular receipt](../full-physical-bridge-lean-receipt.json)
includes each file hash, compile exit, and each axiom audit. Its SHA-256
is `bf729f80af21f29eaf49d4d81ee9881853f7f1a93a6ea9312b4372b5570a1a7b`.
The 962-byte single-file receipt has SHA-256
`dc4cf2dddd0111bd825d0d9b5293e866d2dcb9247b23aad88c81d09912ab33f3`.

Only the official checker run against a subsequently registered upstream
H1 step can produce a catalog verdict. Until then these records establish
the Lean kernel result at the pinned versions.
