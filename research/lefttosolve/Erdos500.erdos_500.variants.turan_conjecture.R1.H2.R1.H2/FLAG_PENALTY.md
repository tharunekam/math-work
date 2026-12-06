# Six-vertex score and one-edge quartets

Let `G` be a tetrahedron-free family of triples on `n` vertices. Write `e` for its number of edges and `q` for the number of four-subsets inducing exactly one edge. The endpoint in `W390Supersaturation.edge_count` is the finite integer inequality

```text
270 n e ≤ 25 n⁴ + 5751 q.
```

The Lean sources have been prepared for the pinned checker. The numerical census below has been replayed. The registered H2 submission follows its own stock-checker path.

## Counting convention

The ordered edge density is `g = 6e/n³`. The ordered one-edge-quartet density is `b = 24q/n⁴`. Both are probabilities under independent sampling with replacement. The proposed bound in these units is `g ≤ 5/9 + (213/40)b`. For positive `n`, the same calculation gives

```text
(40/213)(g − 5/9) + (24/71)(g − 5/9)² ≤ b.
```

The proof keeps a stronger term before applying the second-moment inequality. For a vertex `v`, let (d_v) be the probability that `v` and two independent random vertices form an edge. The retained loss is `(9/5) E[(d_v − 5/9)²]` plus one fortieth of the mean nonnegative flag correction.

## From the finite table to an arbitrary host

1. Sample six ordered vertices independently and pull the host back to the six slots. Complement that pullback inside the twenty slot triples. This construction assigns complement bit one to triples of distinct slots with repeated host labels. Every slot quartet has a complement edge because the pullback is tetrahedron-free.
2. The fifteen guards enumerate every slot quartet once. A three-edge quartet in this complement has exactly one edge in the pullback. There are `15 × n² × 24q` such marked sample–quartet pairs over all six-slot maps.
3. Relabel the slot graph to its least twenty-bit mask. For each eligible mask the W251 integer score, summed over 720 permutations, is at least `−10224 × (number of three-edge quartets)`. Mask 78117 attains equality with one such quartet. The value 10224 is sharp for this local score.
4. Average the score with the W251 identity, retaining the square in the rooted edge density. This yields the stated energy and density inequalities, including the small positive orders. The integer endpoint also covers `n = 0`.

## Reproducing the finite calculation

Run the standalone verifier against the original accepted W251 H1 source. Its Git blob is `6bcd377e52919d114d748e75b07268d7fc8c48fd`.

```sh
node verification/verify_flag_penalty.mjs path/to/accepted-H1.lean
```

The complete expected output is in `verification/six-vertex-flag-penalty.json`. The replay partitions all 1,048,576 labeled masks into 2,136 isomorphism classes. Exactly 964 classes, representing 477,965 labeled masks, meet the nonempty-quartet condition. Direct evaluation of 694,080 ordered scores agrees with the calculation by classes. All 34 score rows from H1 agree as well.

The finite Lean certificate in `W390FlagPenalty.lean` imports eight row files. Its tests use kernel reduction. The conversion to the original integer score, permutation transport, quartet expectation, and final averaging are separate named declarations in the worker audit manifest.
