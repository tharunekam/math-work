# EffectiveCellEnergy and EffectiveCellGrowth checker receipt

Source commits e3f528fb7f71dfc4fbf86624e3005fec3265feb1 and ed1e005926ffe89bfea89cd6b62eacb45f6c7a82. Both modules use pinned Lean core. Working directory /workspace/scratch/2f9ad24c3535/verify-w48/quartic-core, pinned toolchain 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6, x86_64-unknown-linux-gnu, Release).

```sh
leanroot=/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1
export LEAN_PATH="$PWD:$leanroot/lib/lean"
export LD_LIBRARY_PATH=/dev/shm/w48-kernel-lib
"$leanroot/bin/lean" -j1 -M500 -o EffectiveCellEnergy.olean EffectiveCellEnergy.lean
"$leanroot/bin/lean" -j1 -M500 -o EffectiveCellGrowth.olean EffectiveCellGrowth.lean
```

Both commands exited 0 without warnings. The first two lines below are full stdout of the first check, the third line is full stdout of the second check, followed by SHA256s.

```text
'Erdos41.EffectiveCellEnergy.block_energy' depends on axioms: [propext, Quot.sound]
'Erdos41.EffectiveCellEnergy.relative_autocorrelation' depends on axioms: [propext, Quot.sound]
'Erdos41.EffectiveCellGrowth.clean_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
4f94b8b8b1f8b4c0c172ae83e18a882a095c4e75fcf5885222102de27c6b257d  EffectiveCellEnergy.lean
0669322223862c6841e1ca866e400614fe0a0c32d79e6a55c0dc6dcca3c817a2  EffectiveCellEnergy.olean
dbbaddfd8ae975d157f2db1cf68cf41a7bcd89f4cc45fbf00126eadafe20146f  EffectiveCellGrowth.lean
e437e9d57b42a47be127d6381382468b255df0581f12be1068894c5b0135ec42  EffectiveCellGrowth.olean
```

The certified components are the exact error/energy identity for a histogram block, the relative finite-array autocorrelation lower bound, and the existence of a one-percent increment from the geometric endpoint bound. They do not by themselves certify the full effective-density theorem.
