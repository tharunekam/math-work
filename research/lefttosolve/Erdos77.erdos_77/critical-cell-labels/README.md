# Critical grid cell labels for diagonal Ramsey colorings

Let `N = R(k,k) − 1`. Give each of two copies of `Fin N` a red–blue coloring that avoids monochromatic cliques of size `k`. Label each cell of their Cartesian product by one of `q` labels. In a shared row or column use the corresponding seed color. On the other edges permit an arbitrary Boolean rule depending on both endpoint labels and both seed colors.

For every `k ≥ 2^40`, if this grid avoids a monochromatic clique of size `2k`, then **`q > 2^⌊k/200⌋`**. The theorem is `Erdos77CellRules.successful_critical_cell_labels` in `lean/RamseyCellCritical.lean`.

The second theorem permits arbitrary colors outside one class of cells. If edges within the class follow one fixed two-factor Boolean rule and the full grid avoids a monochromatic clique of size `2k`, its cardinality `m` satisfies **`2^⌊k/200⌋ m < N²`**. See `Erdos77CellRules.critical_atom_small` in `lean/RamseyCellAtomCritical.lean`. These theorems constrain a particular construction for Erdős problem 77. The convergence of the full sequence of diagonal Ramsey roots remains open.

## Evidence and replay

The [native verification job](https://github.com/tharunekam/math-work/actions/runs/47681964316/job/146184849763) compiled 35 modules with Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The archived receipt records zero exit codes, 108 named axiom audits, every source and compiler-output digest, and the exact package and invocation metadata. The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`. An [independent Linux run](https://github.com/tharunekam/math-work/actions/runs/47681964330) also passed for the same source revision.

The classical Erdős first-moment bound uses the [formalization by yidiq7/ProbMethodCombinatorics](https://github.com/yidiq7/ProbMethodCombinatorics/blob/12a1781f83ae71745f9bf2ca67afb717125508e5/ProbMethodCombinatorics/Ramsey.lean), based on Yufei Zhao’s *Probabilistic Methods in Combinatorics*. The verifier reads the pinned source directly from its checkout and renames one unused binder for Lean 4.33.1. It checks the before-and-after hashes from the original compiler archive. All 34 remaining module inputs are in `lean/`.

From this directory, after cloning the published project and fetching its pinned commit, verify all sources and archived results with

```sh
python verify_packet.py --published /path/to/ProbMethodCombinatorics
```

For a fresh compiler replay, check out [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its manifest selects Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. In that checkout run `lake exe cache get` and `lake build FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey`. Then run the packet verifier from that checkout using the absolute paths to this packet and to a new output directory.

```sh
lake env python /path/to/critical-cell-labels/verify_packet.py \
  --published /path/to/ProbMethodCombinatorics \
  --lean "$(lake env which lean)" --output /path/to/replay-output \
  --core-overlay "$(lake env printenv LEAN_PATH)"
```
