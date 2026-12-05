# Field-algebra certificate for the cubic moment curve

Source commit `03c79051786b06006d6ec1b59c721cc566fb69ac`; SHA-256 `ef9decc7a5c1c10568349d2eb4e9ebd7c7940e264f6b65494b04169a2b7d6884`. Lean 4.33.1 at revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` checked this source. From the source directory the command was

```sh
fc=/workspace/scratch/09373218be96/lean-audit/fc
paths=( "$PWD" "$fc"/.lake/packages/*/.lake/build/lib/lean )
export LEAN_PATH="$(IFS=:; echo "${paths[*]}")"
/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/lean -j1 -o MomentCurveShift.olean MomentCurveShift.lean
```

Exit status 0, with no warnings. Complete checker output:

```text
'Erdos41.MomentCurveShift.rowAt_iff_two_squares' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.MomentCurveShift.residual_zero_iff_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The first theorem reconstructs actual field parameters from the simultaneous square tests at a prescribed first moment. The second characterizes the true-difference locus. Both assume the characteristic is neither 2 nor 3 and the first shift coordinate is nonzero. The character estimate and integer-lift details are in [MomentCurveShiftSpectrum.md](MomentCurveShiftSpectrum.md).
