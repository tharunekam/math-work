# Quartic Singer plane intersection

Source commits on research/math-fleet/w48: `1acc18bf177f74ed86793b8a2b9c6d49a149a0ac` (QuarticSingerCoset.lean) and `34c5d9171caa57fe5fbfd92f151786a2cdff06f6` (QuarticSingerPlanes.lean). Pure Lean kernel certificates for the quartic Singer model. The unrestricted integer root remains open.

```sh
cd /tmp/w48-discrete-new
export LD_LIBRARY_PATH=/dev/shm/w48-kernel-lib
export LEAN_PATH=$PWD:$PWD/pinned-sysroot:/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/lib/lean
/tmp/w247-stock/lean-4.33.1-linux/bin/lean --version
/tmp/w247-stock/lean-4.33.1-linux/bin/lean -j1 -M440 -o QuarticSingerCoset.olean QuarticSingerCoset.lean
/tmp/w247-stock/lean-4.33.1-linux/bin/lean -j1 -M540 -o QuarticSingerPlanes.olean QuarticSingerPlanes.lean
```

Toolchain:

```text
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
```

QuarticSingerCoset, exit 0:

```text
'Erdos41.QuarticSingerCoset.quadratic_shift_coset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.QuarticSingerCoset.transverse_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
```

QuarticSingerPlanes, exit 0:

```text
'Erdos41.QuarticSingerPlanes.coset_in_plane' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.QuarticSingerPlanes.quadratic_shift_planes_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

SHA256:

```text
a64cec82c657b736a9f2699279b35732764c054d80fc1b4e127e50eaa142d355  QuarticSingerCoset.lean
2561faea321d17ddae044a397dc94d77557c7401ae63ca4bca7d48e42fc63ae1  QuarticSingerCoset.olean
92dd7e27b8a6d4693631a430cd4d8fe05fd9fa7c79c9ca72b9cfbb3371248dc4  QuarticSingerPlanes.lean
85c2a03b81f56c31cd745e9e91e4470ca3cd32fe03c49aedadd8a8f736956862  QuarticSingerPlanes.olean
```
