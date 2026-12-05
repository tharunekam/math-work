# Pinned Lean receipts for cubic Bose fibers over fields and the integers

The three checked source commits are CyclicCubicRoots.lean at `dbeaa0e423063a720358b94ffa27842ea17ed765`, BosePairFibers.lean at `17ad304edda42d22c82b66979f343b05a89c9bb5`, and BoseIntegerFibers.lean at `063c69a378105ee752c3a3c1c02c36f751c8359d`.

The field model assumes a field equipped with an automorphism σ whose third iterate is the identity, and uses the σ-fixed elements as scalars. The q-power Frobenius of the cubic finite-field extension supplies this interface. The field theorem allows every nonidentity shift. The integer transfer assumes an additive-to-multiplicative encoding taking the selected integer vertices injectively into θ+Fix(σ). An arbitrary integer lift of distinct modular logarithms satisfies the condition. Injectivity on the pair sites is proved from the vertex hypothesis.

```sh
cd /tmp/w48-discrete-new
export LD_LIBRARY_PATH=/dev/shm/w48-kernel-lib
export LEAN_PATH="$PWD:$PWD/pinned-sysroot:/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/lib/lean"
/tmp/w247-stock/lean-4.33.1-linux/bin/lean -j1 -M470 -o CyclicCubicRoots.olean CyclicCubicRoots.lean
/tmp/w247-stock/lean-4.33.1-linux/bin/lean -j1 -M510 -o BosePairFibers.olean BosePairFibers.lean
/tmp/w247-stock/lean-4.33.1-linux/bin/lean -j1 -M530 -o BoseIntegerFibers.olean BoseIntegerFibers.lean
```

All three exit statuses were 0. Complete compiler stdout, in command order:

```text
'Erdos41.CyclicCubicRoots.no_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.CyclicCubicRoots.symmetric_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.CyclicCubicRoots.bose_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.BosePairFibers.proportional' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.BosePairFibers.fiber_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.BosePairFibers.fiber_b3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.BoseIntegerFibers.pair_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.BoseIntegerFibers.integer_fiber_b3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.BoseIntegerFibers.integer_no_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```text
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
beb8a65bd16fd3ed438b5ba89e6cf45f68333fae6372778e71e288696553b141  CyclicCubicRoots.lean
3eb6c078ac995dc304d3d949d32db043fb243711c842bb94d9b47877b5f5b642  CyclicCubicRoots.olean
763c165556066e17ac83a1960fba8bf8c02ed30f7091e1ae00aa1ee5d498f9df  BosePairFibers.lean
21458bd414d05ca6a8feee08f04dbd8f47efaeb721ce2d869714b16a55e7e07b  BosePairFibers.olean
d9fc35e48e2c851478726956fb3f2dae21d0aaec20f0ef48d522ca205b2b8f8f  BoseIntegerFibers.lean
da907f6a4f7991b186790130a05c9e082e2a85ce7c90eeee3032c0e478b291e3  BoseIntegerFibers.olean
```

These theorems include unrestricted repetitions within triples. The integer cube obstruction permits equal or opposite directions. They concern the cubic Bose construction and its lifts, and are not a proof of the unrestricted Erdős 41 root.
