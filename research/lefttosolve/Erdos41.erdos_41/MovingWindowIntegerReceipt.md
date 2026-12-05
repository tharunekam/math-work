# Pinned checker receipt for translated clearance and moving-window counts

The source commits are `c0c8427fcd2993adce7c97f08e7f79d6a76410cb` (TranslatedRankClearance), `d184cd92f05ad543e703ddf028441e68bd0190cf` (MovingAnnulusPacking) and `c31cb468dcacc692ea2db1934628dbabc8fecde9` (MovingWindowRetention), all on `research/math-fleet/w48`.

```text
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
```

The final consecutive replay used these commands in the directory containing the three modules. Its parent held the checked CubicWindowPacking and ListTripleBridge objects.

```sh
export LEAN_PATH="$PWD:$PWD/..:/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/lib/lean"
export LD_LIBRARY_PATH=/dev/shm/w48-kernel-lib
for m in TranslatedRankClearance MovingAnnulusPacking MovingWindowRetention; do
  /workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/lean -j1 -M500 -o "$m.olean" "$m.lean" || exit $?
done
```

Exit status 0. Complete compiler output follows.

```text
'Erdos41.TranslatedRankClearance.proper_injective' depends on axioms: [propext, Quot.sound]
'Erdos41.TranslatedRankClearance.interval_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.MovingAnnulusPacking.annulus_depth' does not depend on any axioms
'Erdos41.MovingAnnulusPacking.shared_column' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.MovingWindowRetention.first_band' depends on axioms: [propext, Quot.sound]
'Erdos41.MovingWindowRetention.pair_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.MovingWindowRetention.geometric_loss' depends on axioms: [propext, Quot.sound]
```

```text
6c465ecb8967148f77f69b601c6354e3b58764f015f6fb15e2ae5ddfc4f3dfa7  TranslatedRankClearance.lean
e2c53964b890c4373f6ce9b0832ee5674cf070c9a736fd864ec6748fa6574e47  TranslatedRankClearance.olean
a205f2722b809410146c8cbf4539dc544a17eb906f7d0e9554af40d5b0ce0fdb  MovingAnnulusPacking.lean
49f3f4f84276e1ad3e19a22c3ad8ff1c44c49aabd0f2f7e51715f9dfac5fce77  MovingAnnulusPacking.olean
21cc3afc643630cefefd890d731357470921b6f20be8c94338cb5806c7176e41  MovingWindowRetention.lean
2746f24e0b34524ab66f784ccd614d4bc4128163861b210966ce8fa3143b3f78  MovingWindowRetention.olean
5e191c2c4982089bf79dcf232dc91f3c0c48ce05514781ad45375b9faee03bdf  CubicWindowPacking.lean
713a09246c961141a0970ad3e9be69602fe8322da45e952cbbefc4a4964feefe  CubicWindowPacking.olean
```

The verified statements cover proper and canceled signed records, overlapping old-annulus multiplicity, and the retained-pair charge in the moving-window critical potential argument. The measure-theoretic conclusions are proved in the accompanying research notes. Erdős 41 itself remains open.
