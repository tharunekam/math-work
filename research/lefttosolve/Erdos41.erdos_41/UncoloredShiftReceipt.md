# UncoloredShift checker receipt

Source commit ba6abf57e658d516643ab03226f93812f788f43b. The module imports the lane's previously checked ListTripleBridge and Lean core. Command from /workspace/scratch/2f9ad24c3535/verify-w48/quartic-core:

```sh
LEAN_PATH="$PWD:$PWD/..:/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/lib/lean" LD_LIBRARY_PATH=/dev/shm/w48-kernel-lib /workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/lean -j1 -M500 -o UncoloredShift.olean UncoloredShift.lean
```

Exit 0 with no warnings. Full checker stdout:

```text
'Erdos41.UncoloredShift.shared_slot_recovers' depends on axioms: [propext, Quot.sound]
'Erdos41.UncoloredShift.sharp_pair_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Pinned toolchain: Lean 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release. SHA256:

```text
efd57357ae317b4ac1a819c759efb3aa9681ba9e6ce09b21773582550da53880  UncoloredShift.lean
cd703f67155c1e999aa65c40fab646acdd3627f8a37e84c22a788b66bde943c5  UncoloredShift.olean
8e3830f531f4a084ee20e7807e922dd9777e55b084aaea122dce04c25da6bc65  ../ListTripleBridge.lean
825aaf1d58a7edd13f31b696550ea0aa51c6d6f780b3a538144e756f6af42aa7  ../ListTripleBridge.olean
```
