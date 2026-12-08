# Prime-covering tree for the abundance search

Lean 4.33.1 checks the complete finite row for base 5849. The theorem
`WitegRow5849.root_excluded` takes a realization predicate and the three
mathematical implications in `WitegRow5849.LocalSound`. It then excludes the
initial state with slab 2048, ratio 1, and tags 31, 223 and 607.

| Local implication | Information checked for this row |
|---|---|
| A flagged lower state excludes a realization | `lowerFlag_sound` proves that the observed ratio is at least the target. |
| A flagged upper state excludes a realization when the tag floors have certificates | `upperFlag_sound` finds the arithmetic block at the state's exact effective slab and tags. It gives certified floors and the strict upper cross-product for the state's ratio. |
| A realization at an expandable state has a realized child in the checked branch | Every one of the 51 internal states has a positive ratio gap and satisfies the mode-dependent cutoff. The full child lists account for all 129 edges, including the selected prime factors, remaining tags and normalized ratio. |

The 130 states comprise 8 lower leaves, 71 upper leaves and 51 expansions.
Each of the 122 states that reaches the upper test has a checked six-slab
lookahead. Each supplied elimination of a candidate with an admissible odd
part and elementary congruences exhibits a proper nontrivial divisor.
The `covers` theorem retains every genuine prime, even if the list includes
extra entries. The finite row theorem and the flag theorems depend on
`propext` and `Quot.sound`. The combined theorem for the membership and
exact floors of every supplied arithmetic block depends only on `propext`.

## Reproduce a full row

Run from a checkout holding the source and arithmetic archive, with Python 3
and the stock Lean 4.33.1 release on the path.

```sh
python3 verification/erdos1052/witeg-forest/prime-cover/replay_row.py \
  --repo . --w 5849 --work /tmp/witeg-cover-5849
```

Each base uses its own build directory. Change `--w` to prepare or prove
another base in `row-arithmetic.jsonl.gz`. An alternate archive can be given
with `--archive`. With `--prepare-only` the script reconstructs all states
and checks their correspondence with the supplied arithmetic observations.
The default proceeds through stock Lean kernel compilation and checks the
final theorem receipt. The optional `WITEG_LEAN_LOCK` environment variable
can serialize compiler invocations on a shared Linux machine.

For the recorded first row, `generated-5849.tar.gz` contains 195 individually
checked floor, level, and branch source files. `closure-5849.tar.gz` contains
the 22 successive root-closure source files. Ordered arithmetic observations
and the runtime tree may use different depth-first ordering. The generator
joins them on the complete state, including the raw slab, both ratio
coordinates, and all tags.

The native 922-row replay measures the original Fermat-filtered computer
search. This certificate proves that its observed first-row counters and
edges also admit a genuine-prime-covering mathematical tree. Application to
a unitary-perfect integer requires proofs supplying `LocalSound`.
