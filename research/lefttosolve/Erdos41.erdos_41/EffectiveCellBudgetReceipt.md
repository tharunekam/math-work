# EffectiveCellBudget checker receipt

Source commit 9ad1d8781e8493ab7b496fc3ed041b2a171b7739. Working directory /workspace/scratch/2f9ad24c3535/verify-w48/quartic-core. Pinned Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6, x86_64-unknown-linux-gnu, Release). Exact command:

```sh
LEAN_PATH="$PWD:$PWD/..:/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/lib/lean" LD_LIBRARY_PATH=/dev/shm/w48-kernel-lib /workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/lean -j1 -M500 -o EffectiveCellBudget.olean EffectiveCellBudget.lean
```

Exit 0, no warnings. Full stdout plus SHA256s of source, object and the direct lane dependency:

```text
'Erdos41.EffectiveCellBudget.missing_predecessor_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.EffectiveCellBudget.absolute_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
11116faa06f310e78241b855e9ce26fd2fa42c7d399390ae2e379447963ddb66  EffectiveCellBudget.lean
66dcacd99845447ceeacb812337e4d65fd1074eed35a6a22a3cbdca185b944c8  EffectiveCellBudget.olean
5e191c2c4982089bf79dcf232dc91f3c0c48ce05514781ad45375b9faee03bdf  ../CubicWindowPacking.lean
713a09246c961141a0970ad3e9be69602fe8322da45e952cbbefc4a4964feefe  ../CubicWindowPacking.olean
```

The two certified statements are the exact finite predecessor block bound and cross-shell integer charge at a fixed absolute resolution. The dyadic autocorrelation and full effective-density assembly are proved in the companion written argument.
