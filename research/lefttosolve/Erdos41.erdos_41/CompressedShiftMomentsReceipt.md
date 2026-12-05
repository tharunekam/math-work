# CompressedShiftMoments kernel receipt

Source commits 0e941ec66675c16c13fab8c883df4a34d624c716 (ShiftConic) and c2ae749d86ea354ddfa80082b8b9914985e988a6 (CompressedShiftMoments). Files use pinned Lean core. Working directory /workspace/scratch/2f9ad24c3535/verify-w48/quartic-core.

```sh
leanroot=/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1
export LEAN_PATH="$PWD:$leanroot/lib/lean"
export LD_LIBRARY_PATH=/dev/shm/w48-kernel-lib
"$leanroot/bin/lean" -j1 -M500 -o ShiftConic.olean ShiftConic.lean
"$leanroot/bin/lean" -j1 -M500 -o CompressedShiftMoments.olean CompressedShiftMoments.lean
```

Both exit statuses 0. No warnings. The first command's full stdout:

```text
'Erdos41.CompressedShiftMoments.conic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Second command's full stdout followed by SHA256s:

```text
'Erdos41.CompressedShiftMoments.conic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.CompressedShiftMoments.convex_indices' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.CompressedShiftMoments.mixed_recovers' depends on axioms: [propext, Classical.choice, Quot.sound]
158fb0ca97bdd8964fc292c8526b9e2657a39bb4f4fd06747489b9847e4bebd9  ShiftConic.lean
b1154ddfb640db0c2e54ecd16bca9aa06ed0c2474bf91db1de7de08802ed98bb  ShiftConic.olean
1260fc4d6fb216618cd097bf5b98a2a100cafeb96e25da245b96d39d590e8632  CompressedShiftMoments.lean
1ba66190bed1b62966b5c257fc8cfcddbddba07cb84909a7910c69d100c07d82  CompressedShiftMoments.olean
```

Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6), x86_64-unknown-linux-gnu, Release. This verifies the exact integer moment and conic arguments in the compression, independent of the remaining field and cluster-counting steps.
