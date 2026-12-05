# Pinned checker receipt for the projective quartic Singer fiber

Exact source revisions on research/math-fleet/w48:

- QuarticProjectiveLine.lean — `d2f6f046ddebaf51121c83c004105630dcadbab1`
- QuarticSingerFibers.lean — `05c97c6ef275e4fea5529a48f0bb58c905182d53`

Pinned Lean is version 4.33.1, x86_64-unknown-linux-gnu, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The four dependencies QuarticSingerCoset, QuarticSingerPlanes, QuarticSingerLine, QuarticSingerPolynomials were recompiled from their checked-in sources in this same directory on the restored host. They reported the same axioms as in their individual receipts.

```sh
cd /workspace/scratch/2f9ad24c3535/verify-w48/quartic-core
leanroot=/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1
export LEAN_PATH="$PWD:$leanroot/lib/lean"
export LD_LIBRARY_PATH=/dev/shm/w48-kernel-lib
"$leanroot/bin/lean" -j1 -M500 -o QuarticProjectiveLine.olean QuarticProjectiveLine.lean
"$leanroot/bin/lean" -j1 -M500 -o QuarticSingerFibers.olean QuarticSingerFibers.lean
```

Complete stdout, in order, both exit statuses 0, no warnings:

```text
'Erdos41.QuarticProjectiveLine.projective_b3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.QuarticSingerFibers.transverse_fiber_b3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

SHA256:

```text
b94334f6580d499140a140a35c3b7c4b1f8b8d52ef540023711fea560165b810  QuarticProjectiveLine.lean
16d1d17b39c180201e8bf92850f2f6d0ebcaae6ca01fe8902c1634226b0a82fe  QuarticProjectiveLine.olean
f9bbfcee049b03244d1e8ec911d1cf0d83b71701b25188aa8b05e67f54419e30  QuarticSingerFibers.lean
593f6f12576f839e7a0245bf144204551acb7f30b19635b863351a4b80eca791  QuarticSingerFibers.olean
```

The result concerns six arbitrary nonzero sites in a common transverse shift of the quartic polynomial plane, modulo nonzero fixed scalars. This is a finite-template obstruction for Erdős 41.
