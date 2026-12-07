# Regular cyclic 32-mark packings at square sum 288

Assume 32 positive nonpivot marks, each of weight three, and assume the additive group of integers modulo 32 acts regularly on the marks and preserves the abstract block system. The 72 blocks are the four short marks in each of the 72 nonpivot selected planes. Every mark belongs to nine blocks and a pair of marks occurs in at most one. The following census uses only the abstract cyclic action. In particular no extension of that action to a projective collineation is needed.

## Enumeration

The stabilizer of a four-subset has order 1, 2 or 4. The only orbit of length eight is the collection of eight cosets of {0,8,16,24}. Any orbit of length 16 consists of blocks invariant under addition by 16. These blocks contain 32 antipodal-pair incidences among only 16 antipodal pairs, which violates linearity. Consequently the 72 blocks consist of the eight cosets and two distinct length-32 orbits.

For a length-32 block orbit a base must have six distinct undirected cyclic distances, with neither 8 nor 16 present. Two such bases are compatible precisely when their distance sets do not overlap. Of 500 intrinsically linear full orbits, 288 are compatible with the cosets. Exactly 256 unordered pairs of these 288 are compatible. Unit multiplication on the cyclic group partitions these labelled designs into 16 classes of 16 each.

The independent coverage check constructs the translations of each of the 35,960 individual four-subsets. It recovers the unique short orbit, seven nonlinear length-16 orbits, and 1,120 length-32 orbits, of which 500 are linear. It then reproduces all 256 compatible base pairs by testing for repeated literal pairs of marks.

## Six-generator certificates

Any three points of a marked quadrangle span its original host plane. Starting with at most six marked rays, the fourth point of any block with three known points can therefore be adjoined while keeping rank at most six. A rank-six ternary space has only 364 projective points; the 72 hosts occupy 648 distinct ordinary points. Hence capturing all 72 contradicts realization.

There are direct six-generator certificates for 144 labelled systems, in unit classes 0, 2, 3, 5, 6, 9, 10, 13, and 15. Each spans all 32 marked points and all 72 host planes. The JSON supplies the original six labels and every successive block and new label for each of the 144 systems.

For each other representative all 169,911 six-subsets containing label 0 were checked. Translation ensures coverage for arbitrary six-subsets, and monotonicity handles smaller sets. Independent synchronous and sequential closure algorithms agree on the exact maximum number of captured blocks.

| Unit class | Maximum blocks in a direct six-generator closure |
|---|---:|
| 1 | 7 |
| 4 | 7 |
| 7 | 6 |
| 8 | 6 |
| 11 | 6 |
| 12 | 8 |
| 14 | 7 |

## Equal rank-six spans

Two different selected planes can meet only in a shared short mark. Their four short marks are listed in their blocks. Consequently a disjoint pair of blocks represents two disjoint projective planes, and their vector spaces span rank six. Any two subspaces of rank at most six containing both planes therefore coincide. This offers an additional inference beyond closing one seed set at a time.

| Unit class | Six labels for the first subspace | Six labels for the second | Two disjoint blocks common to the resulting subspaces |
|---|---|---|---|
| 4 | 0, 1, 3, 9, 17, 21 | 12, 13, 14, 15, 16, 17 | {0,17,21,26} and {12,13,15,25} |
| 11 | 0, 1, 2, 3, 5, 13 | 11, 12, 13, 14, 15, 17 | {0,1,3,21} and {2,13,14,16} |

In either case, closing the two seed sets, identifying their common subspace, and closing their union reaches all 32 points and all 72 blocks. Each certificate takes three rank statements and 28 applications of the quadrangle rule. The Node checker transports the full proof to each of the sixteen labelled designs in each class and replays every point and block in the target's own coordinates.

These two arguments exclude 176 of the 256 labelled designs. The five remaining classes are 1, 7, 8, 12, 14. The separate affine-hyperplane moment argument handles those 80 labelled designs.

## Reproduction

Run the following commands in this directory. The two independent closure replays require Python 3 and NumPy. Compiling the search uses a C++20 compiler. The rank certificate checker uses stock Node.js.

```sh
python classify_cyclic.py
python replay_cyclic.py
python independent_residual.py
node verify_rank.mjs
```

The first program rewrites the complete catalogue deterministically. The second enumerates every quadruple and replays all 4,496 coordinate steps in the catalogue, including the maximum witnesses for the seven direct residual classes. The third independently audits all seven residual maxima. The fourth independently verifies the rank proofs for 32 additional labelled designs. The optional rank_gluing.py is the discovery source for the equal-span certificates.
