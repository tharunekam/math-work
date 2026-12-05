# Pair-sum rectangle and local packing certificate

Source commit `4594866c8bd938ec703f43f0284333be69543926`, SHA-256 `d9a2e254c4795205aba25cce37cc8adcc8da1447572be5e63ff308f1e0aa8a5d`. Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, checked the module with the already verified `PairSumShiftGap` dependency in the local verification path. The working directory was `/tmp/w48-discrete-new`.

```sh
export LEAN_PATH=/workspace/scratch/2f9ad24c3535/verify-w48
/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/lean -j1 -o PairSumRectangles.olean PairSumRectangles.lean
```

Exit status 0. Complete compiler stdout:

```text
'Erdos41.PairSumRectangles.permanent_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.PairSumRectangles.true_rectangle_site' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.PairSumRectangles.true_transverse' depends on axioms: [propext, Quot.sound]
'Erdos41.PairSumRectangles.no_true_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.PairSumRectangles.direct_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.PairSumRectangles.packing_window' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are finite structural theorems controlling off-difference pair-sum sites. The unrestricted cubic-density assertion remains open.
