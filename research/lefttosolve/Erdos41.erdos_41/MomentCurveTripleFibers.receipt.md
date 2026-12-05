# Pinned checker receipt for B₃ uniqueness in transverse shift fibers

Source commit `7c5bc678b43e5bc01c68014ea7e50ff005127de0`. The local dependency is MomentCurveCubes.lean at `46fe3787b7574db7f0026d71cfe013425640b929`. This checker uses Lean core's field and permutation interfaces.

```sh
cd /tmp/w48-discrete-new
export LD_LIBRARY_PATH=/dev/shm/w48-kernel-lib
export LEAN_PATH="$PWD:$PWD/pinned-sysroot:/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/lib/lean"
/tmp/w247-stock/lean-4.33.1-linux/bin/lean -j1 -M620 -o MomentCurveTripleFibers.olean MomentCurveTripleFibers.lean
```

Exit status 0. Full compiler output:

```text
'Erdos41.MomentCurveTripleFibers.power_sum_permutation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.MomentCurveTripleFibers.transverse_fiber_b3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```text
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
9e01930b8187c79f26bd2094098aeb0e13207ffff137b2a7153c148eafe820af  MomentCurveTripleFibers.lean
4b6cd772f7a68a9c15889e9c886665ef74d0016cc2ab9a31db193a2fcd5b19c2  MomentCurveTripleFibers.olean
bb74518d574f36c966cce754ad653732eb9df73d472f61515f95aef38b0a4944  MomentCurveCubes.olean
```

A source scan found zero placeholder or axiom-declaration tokens. The second theorem states permutation equality of the entire three physical field-coordinate points under equality of their three coordinatewise sums. Repetitions are permitted. The unrestricted infinite integer conjecture remains open.
