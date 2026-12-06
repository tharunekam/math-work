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

## High one-edge density

For a uniformly chosen ordered pair of vertices, let `A` be the mean square of its normalized codegree. The exact four-slot edge and adjacent-face moments are `4g` and `6A`. Averaging the parity of the five four-subsets in a five-slot host gives `b + 3A ≤ 3/5 + g`.

On seven vertices, write `e₇` for the number of edges, `b₇` for the number of one-edge quartets, and `P₇` for the sum over quartets of the number of pairs of present faces. The finite calculation gives

```text
10 b₇ ≤ 105 + 25 e₇ − 8 P₇.
```

The equivalent signed sum weights quartets with zero, one, two and three edges by 4, −1, 10 and −3. Each quartet occurs in three six-vertex deletions. A negative seven-vertex sum would therefore have a negative six-vertex deletion. Exactly five least six-vertex masks have negative weight. The Lean table checks every possible link for the seventh vertex over each of these five bases.

The independent seven-vertex enumeration covers 6,328,684,392 labeled tetrahedron-free hosts. Two counts agree on the multiplicities of all 1,185 triples `(e₇,b₇,P₇)`. Run `node verification/seven-hosts.mjs` to reproduce the receipt or add `--table` to print every multiplicity.

Averaging all seven slots of an arbitrary host gives `b + (24/5) A ≤ 3/10 + (5/2) g`. Since `A ≥ g²`, ordered one-edge density at least 28/135 forces ordered edge density at most 5/9. The exact formal statement is `W390SevenDensity.five_ninths_of_large_defect`. Native verification is pending.

## Unordered four-subsets and the remaining interval

For a tetrahedron-free host on `n ≥ 4` vertices with at least `(28/135) choose(n,4)` one-edge quartets, the unordered edge density is at most `5/9 + 877/(255n)`. The estimate includes equality at the quartet threshold. Consequently the large-order H3 implication holds for every fixed threshold at least 28/135, in the normalization and quantifier order of the registered statement. See `W390UnorderedThreshold.h3_large_defect`.

For ordered samples, put `x = g − 5/9`. Combining the two signed-score estimates confines the one-edge density to the interval

```text
(40/213)x + (24/71)x² ≤ b ≤ 28/135 − (17/6)x − (24/5)x².
```

Eliminating `b` yields `10944 g² ≤ 5725 g + 639`. The conditional theorem `W390DefectWindow.unrestricted_of_middle` displays the remaining open interval in unordered quartet counts. A bound on that interval would settle the unrestricted upper-density implication. The worker's claimed registered theorem remains H2.

The separate numerical replay `verification/seven-flag-support.mjs` also records the original W251 score on the seven six-vertex deletions. At edge density 5/9 its four-statistic relaxation lowers the upper endpoint to 1730/8343, an improvement of 2/41715. Its full multiplicity table contains 184,833 signatures. The corresponding certificate is numerical. The Lean endpoint above uses 28/135.
