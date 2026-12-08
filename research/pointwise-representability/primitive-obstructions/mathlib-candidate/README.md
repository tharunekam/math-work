# Pinned Mathlib replay for the full two-square equivalence

The canonical source is `SunPrimitiveObstructions.lean` in this directory (SHA-256 `30d0ed77b4336aaeec12d4a3d037b4b4029309481d30a504430a72dd16b7c613`, Git blob `6ff6a2e307ef359c34235a6b0731ae828a24947b`). Its target `norm_iff_small` uses the converse of Fermat's two-square theorem. At Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, that interface is `Nat.eq_sq_add_sq_iff` in `Mathlib/NumberTheory/SumTwoSquares.lean`, line 211.

Use the hydrated formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and stock Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Set `FORMAL` to that checkout and `SOURCE` to the absolute source-file path above. The target is staged outside the checkout so these commands do not edit the project.

```sh
set -eu
stage=$(mktemp -d)
mkdir -p "$stage/lemmas"
cp "$SOURCE" "$stage/lemmas/SunPrimitiveObstructions.lean"
cat >"$stage/Audit.lean" <<'LEAN'
import lemmas.SunPrimitiveObstructions
#print axioms SunPrimitiveObstructions.Norm
#print axioms SunPrimitiveObstructions.Obstructs
#print axioms SunPrimitiveObstructions.companion
#print axioms SunPrimitiveObstructions.norm_iff_small
LEAN
cd "$FORMAL"
export stage
lake env sh -ec '
  LEAN_PATH="$stage:$LEAN_PATH"; export LEAN_PATH
  lean --version
  lean -j1 -DwarningAsError=true -R "$stage" -o "$stage/lemmas/SunPrimitiveObstructions.olean" "$stage/lemmas/SunPrimitiveObstructions.lean"
  leanchecker -v lemmas.SunPrimitiveObstructions
  lean -j1 -DwarningAsError=true -R "$stage" "$stage/Audit.lean"
'
```

On this host a public-module version of the source was terminated by SIGKILL before any Lean diagnostic, first on the standard direct import after 354 seconds and again using a public-artifact setup. No successful receipt has been claimed for the canonical source. The independent core-only theorem and its stock kernel receipt are in `lemmas/SunInertCompanion.lean` and `verification/pointwise-representability/inert-companion.json`. They give the second prime, the strict square-root restriction, and a proof that an exact odd inert valuation excludes a two-square representation.

A final [cold-build receipt](pinned-local-attempt.json) binds the original candidate and all pins. The host killed Lean before diagnostics after 144.5 seconds at 622,796 KiB peak RSS. [The hosted Ubuntu check](https://github.com/tharunekam/math-work/actions/runs/48007873089) uses the same candidate and pinned dependency closure.

The [verified Lean source](../../../../lemmas/SunPrimitiveObstructions.lean) preserves both theorem statements. Three syntax changes fix warnings emitted by the pinned compiler for the original candidate. The [original diagnostics](../../../../verification/pointwise-representability/hosted-replay/original-converse-diagnostics.json) and [successful pinned compile, independent kernel replay and declaration axioms](../../../../verification/pointwise-representability/hosted-replay/repaired-converse.json) are archived separately. The Ubuntu job above targets the original source blob.
