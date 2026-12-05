# Pinned Lean checker receipt for the single-vertex replacement lemma

Source commit `9b0260c79306aad837491bf6d556a2df51f15375` on `research/math-fleet/w48`. This verifies the one-replacement overlap bound used in PairSumCodeDistance.md. The arbitrary-cardinality code-distance result and the infinite Erdős 41 root are separate assertions.

The checker was run in a directory containing the previously pinned ListTripleBridge object. The modern module loads only ListTripleBridge, which imports Lean core. The compiled executable and standard-library object overlays were from the pinned Lean 4.33.1 release.

```sh
cd /workspace/scratch/2f9ad24c3535/verify-w48
export LD_LIBRARY_PATH=/dev/shm/w48-kernel-lib
export LEAN_PATH="$PWD:/tmp/w48-discrete-new/pinned-sysroot:/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/lib/lean"
/tmp/w247-stock/lean-4.33.1-linux/bin/lean -j1 -M600 -o SingleReplacement.olean SingleReplacement.lean
```

Exit status 0. Complete compiler output:

```text
'Erdos41.SingleReplacement.at_most_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```text
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
73c70ee2772d66982950d656911c5df28cd77af257d9daec874b328542222d5f  SingleReplacement.lean
0e50c2b240a3629b9cdcb16d01a17b498e4eddcf7c8179bdabefaef6b5fc2689  SingleReplacement.olean
8e3830f531f4a084ee20e7807e922dd9777e55b084aaea122dce04c25da6bc65  ListTripleBridge.lean
```

The source token scan found zero proof placeholders and zero axiom declarations.
