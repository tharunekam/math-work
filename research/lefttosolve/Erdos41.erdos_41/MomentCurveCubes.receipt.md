# Pinned checker receipt for transverse moment-curve fibers

At source commit `46fe3787b7574db7f0026d71cfe013425640b929` the module verifies the uniform affine-graph equations, horizontal first-moment constraint, and the impossibility of a nonzero-sided transverse cube. The module uses Lean core's commutative field typeclass and its polynomial arithmetic checker.

```sh
cd /tmp/w48-discrete-new
export LD_LIBRARY_PATH=/dev/shm/w48-kernel-lib
export LEAN_PATH="$PWD/pinned-sysroot:/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/lib/lean"
/tmp/w247-stock/lean-4.33.1-linux/bin/lean -j1 -M570 -o MomentCurveCubes.olean MomentCurveCubes.lean
```

Exit status 0. Full compiler output:

```text
'Erdos41.MomentCurveCubes.transverse_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.MomentCurveCubes.horizontal_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.MomentCurveCubes.transverse_face' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```text
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
d64c016a4b1ebff4ad8edfc8a13875e69ff54a51389bef41cb3e4dab591d7402  MomentCurveCubes.lean
bb74518d574f36c966cce754ad653732eb9df73d472f61515f95aef38b0a4944  MomentCurveCubes.olean
```

The theorem is uniform in the field under the stated characteristic conditions. It concerns a restricted finite model of the infinite Erdős 41 problem.
