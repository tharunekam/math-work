# Exact signed-slot deficit and odd-shift certificate

Source commit `08a2cc4cd42e0543ec09b3de5256a6da1421369e` has blob `0db32687468f92522ad3857e6b58da454fd558fe` and SHA-256 `8e48ebeb537fca27a3b6011dc95e507726eab3205d88c9d587fb2b119108429f`. The direct `FourTermShiftMatching.lean` dependency has SHA-256 `6e8b4a49e434e01af5f14d8ef5835837239cb37c94fdffc4e554422bc30d2fc5`. Using Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, the module compiled in the local verification checkout by the following command, with exit status 0:

```sh
LEAN_PATH=. /workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/lean -j1 -o PairSumShiftGap.olean PairSumShiftGap.lean
```

Complete stdout:

```text
'Erdos41.PairSumShiftGap.off_difference_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.PairSumShiftGap.on_difference_readout' depends on axioms: [propext, Quot.sound]
'Erdos41.PairSumShiftGap.slot_deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.PairSumShiftGap.off_twice_difference_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.PairSumShiftGap.odd_shift_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For an odd shift outside the original difference set, three times the number of selected ordered two-sum records plus the count with distinct entries on both sides is at most twice the ambient number of vertices. The exact deficit identity also counts unused positive and negative slots. All assertions allow repeated summands. The unrestricted asymptotic Erdős theorem remains open.
