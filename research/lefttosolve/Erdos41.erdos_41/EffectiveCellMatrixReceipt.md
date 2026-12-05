# Erdős 41 checker receipt for the effective signed charge matrix

Commit `daed43c49035120f64d6dbe86c76b59eaa6f0368` on `research/math-fleet/w48`. The pinned Linux x86_64 Lean was 4.33.1, revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The working directory held EffectiveCellMatrix and EffectiveCellBudget and its parent held CubicWindowPacking and ListTripleBridge.

```sh
LEANROOT=/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1
LEAN_PATH="$PWD:$PWD/..:$LEANROOT/lib/lean" LD_LIBRARY_PATH=/dev/shm/w48-kernel-lib "$LEANROOT/bin/lean" -j1 -M500 -o EffectiveCellMatrix.olean EffectiveCellMatrix.lean
```

Exit status 0. Complete diagnostic and axiom output:

```text
'Erdos41.EffectiveCellMatrix.charge_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.EffectiveCellMatrix.row_limit' depends on axioms: [propext, Quot.sound]
```

```text
1ab724993d4260daf84a730d518784170442128301a00fa8dfd95a335197d12e  EffectiveCellMatrix.lean
eda7eac7ae4da31287854b899cae190ce40379185b604fdf62463f836d62d35d  EffectiveCellMatrix.olean
11116faa06f310e78241b855e9ce26fd2fa42c7d399390ae2e379447963ddb66  EffectiveCellBudget.lean
66dcacd99845447ceeacb812337e4d65fd1074eed35a6a22a3cbdca185b944c8  EffectiveCellBudget.olean
5e191c2c4982089bf79dcf232dc91f3c0c48ce05514781ad45375b9faee03bdf  CubicWindowPacking.lean
713a09246c961141a0970ad3e9be69602fe8322da45e952cbbefc4a4964feefe  CubicWindowPacking.olean
```

The two theorems establish the upper weighted charge of the finite shell-resolution matrix and its consequence for the number of heavily charged rows. The unrestricted root remains open.
