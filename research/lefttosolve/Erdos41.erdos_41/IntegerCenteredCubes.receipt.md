# Integer centered cubes

Source commit `f80525bc2bc56e224bfa8e378df23ac195f21594` on research/math-fleet/w48. Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6) checked the equivalence on arbitrary possibly infinite integer sets and their symmetric slices.

```sh
cd /workspace/scratch/2f9ad24c3535/verify-w48/quartic-core
export LD_LIBRARY_PATH=/dev/shm/w48-kernel-lib
export LEAN_PATH=$PWD:/dev/shm/w48-core-overlay:/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/lib/lean
/tmp/w247-stock/lean-4.33.1-linux/bin/lean -j1 -M290 -o IntegerCenteredCubes.olean IntegerCenteredCubes.lean
```

Complete stdout, exit 0:

```text
'Erdos41.IntegerCenteredCubes.centered_iff' depends on axioms: [propext, Quot.sound]
'Erdos41.IntegerCenteredCubes.reflection_slice' depends on axioms: [propext, Quot.sound]
```

SHA256:

```text
58c486e2b3c8c7d72c2a51f6b3234313bd81bcfb8dc5d339046e5376a407fde2  IntegerCenteredCubes.lean
2de80288da98fae6d24f9d1d533464774af79344df6d770e49d5199e5354e478  IntegerCenteredCubes.olean
```
