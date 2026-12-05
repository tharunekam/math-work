# Pinned projective cube classification

Source revision `bd379aa42dc69730aa2f2c4beea14303b249e3d7` of research/math-fleet/w48. The local dependency chain is recorded in QuarticSingerFibers.receipt.md. Pinned Lean is 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6).

```sh
cd /workspace/scratch/2f9ad24c3535/verify-w48/quartic-core
leanroot=/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1
export LEAN_PATH="$PWD:$leanroot/lib/lean"
export LD_LIBRARY_PATH=/dev/shm/w48-kernel-lib
"$leanroot/bin/lean" -j1 -M500 -o QuarticSingerCubes.olean QuarticSingerCubes.lean
```

Complete stdout, exit 0:

```text
'Erdos41.QuarticSingerCubes.nonscalar_moves_class' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.QuarticSingerCubes.plane_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
```

SHA256:

```text
805ba5edd42daee7ec82cc71703a58475da7813316392756adb99ebdb88b8fb4  QuarticSingerCubes.lean
cf8e2b609fae93fff7ce0795925906d43aefbdff5df53b2cb351ec87c2a939d3  QuarticSingerCubes.olean
```

All eight sites are actual members of the quartic polynomial plane; all three projective directions are nontrivial and may coincide. The conclusion simultaneously places the three directions in the quadratic subfield and the base vertex in the explicit distinguished coset. It is a finite-model result.
