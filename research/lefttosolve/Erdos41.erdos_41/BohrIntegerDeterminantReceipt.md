# Integer Bohr lattice kernel receipt

Research lane w48. Checked source commit 4e3a5969e84e8469eb819a6d520d6c80f65cea8b. Source file BohrIntegerDeterminant.lean imports pinned Lean core only. Working directory /workspace/scratch/2f9ad24c3535/verify-w48/quartic-core.

Exact checker invocation from replay:

```sh
leanroot=/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1
export LEAN_PATH="$PWD:$leanroot/lib/lean"
export LD_LIBRARY_PATH=/dev/shm/w48-kernel-lib
"$leanroot/bin/lean" -j1 -M500 -o BohrIntegerDeterminant.olean BohrIntegerDeterminant.lean
```

Exit status 0; no warnings. Full checker stdout, SHA256 of source and object, and version follow.

```text
'Erdos41.BohrIntegerDeterminant.determinant_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.BohrIntegerDeterminant.primitive_index' depends on axioms: [propext]
'Erdos41.BohrIntegerDeterminant.short_arc_index' depends on axioms: [propext, Classical.choice, Quot.sound]
42813cbe78c80db755f9df3fc0d6ee8b57ec8eabbcdcef21ef172c2b0c180fbe  BohrIntegerDeterminant.lean
dfcc84fb059bbb295a268fa110c46ae3785db198649d852e72d28b9143df1797  BohrIntegerDeterminant.olean
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
```

The final declarations use only the standard kernel axiom set as printed above. This verifies the integer collinearity and primitive-index component of the Bohr occupancy argument.
