# Period-16 Green sums on the two Rule 30 flanks

For a width-`w` strip, each moving diagonal supplies a 16-bit temporal word. Adjacent words define a word of pair products. The Green mask maps each of those words to a Boolean contribution at an output phase. The XOR of the first `w` contributions depends on just the two outer and two inner cell words.

`Rule30SilentStrips.left` and `Rule30SilentStrips.right` prove the following exact zero sums. Words encode the value at absolute phase `s` in bit `s % 16`.

| Flank | Pair diagonals removed | Outer two words | Inner two words |
|---|---:|---|---|
| Left | 53,451 | 0, 65535 | 52512, 27638 |
| Right | 3 | 65535, 43690 | 52428, 46260 |

The hypotheses specify these four endpoint words and the period-16 moving Rule 30 update inside the stated strip. The left indexing starts one column outside the cone. In particular its last two entries have physical offsets 53,450 and 53,451 from the left light-cone edge. Both conclusions hold at every output phase.

The proof uses the true cyclic Green recurrence. In `Rule30Flux16.diff_mask`, applying the mask at offset `a` to the temporal difference of any word gives the XOR of the masks at offsets `a+1` and `a+2`. The moving Rule 30 update writes each pair-product word as that temporal difference plus two cell words. Intermediate columns then occur twice and cancel. The verified finite endpoint calculations finish each flank.

The full single-seed center-density question still requires control of interior contributions. The separate physical singleton binding at age 71,609 is tracked on the W383 research branch.

## Replay

Use Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The five files use only Lean's core library. From this directory run

```sh
export LEAN_PATH="$PWD"
for name in PairFlux FluxCore Flux16 BoundedPairFlux ConcreteStrips; do
  lean -j1 -DwarningAsError=true -o "$name.olean" "$name.lean" || exit "$?"
done
```

The accompanying receipt records each source hash, command, exit code, and axiom output. The declarations use only `propext` and `Quot.sound`.
