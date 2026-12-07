# The two outer signed spheres under reduction from 4096 to 2048

Write G(n) for SL(2,Z/n), with the four original signed generators T,T^-1,S,S^-1. The complete preimage in G(4096) of the 214 matrices at signed distance 53 in G(2048) has the following exact distances.

| Signed distance | Number of matrices |
| --- | ---: |
| 53 | 1,230 |
| 55 | 278 |
| 57 | 204 |

Each of the 214 source matrices has eight lifts. Every entry of the attached shards is an individual matrix, with four residue coordinates, the exact signed distance, and an integral determinant-one matrix attaining it. Source coordinates distinguish central signs.

## Exhaustion

The whole level-2048 computation gives signed diameter 54, with 18 matrices at 54 and 214 at 53. Its exact physical top ranks and signed right matchings are bound by f8e0845f4e9cc434edbbe9cbf0e946cef1c0f163. The anchor assignment and exhaustive program used here are at f1ea77823248bb3a3cea4df3c5bcf2673f19dcec. There are 39 anchor sets. Two are full preimages of scalar matrices modulo 1024. The other 37 are translation matrices modulo 2048 with an even exponent, allowing the central sign. For each of the 214 physical sources the assignment specifies an optional single **left or right** generator, conjugation by diag(1,-1), and central sign. The inverse transformation recovers the exact original coordinates.

If an original target admits a spelling of length at most 59, reversing the assigned step gives an integral anchor whose projective length is at most 60. Reflection and total sign preserve projective length. The exhaustive integral trace/divisor and translation-anchor bounds in the source therefore cover every such possibility. For each integral determinant-one anchor, undo reflection/sign and the marked step on its recorded side. Compute the signed length of the resulting integral matrix. A negative pure translation costs two additional rotations. All other nonpure matrices have a projective shortest spelling with a rotation, and its sign can be changed by reversing the sign of that rotation. Quotient word length is the minimum signed integral word length over the residue class.

The eight original shard outputs examined 158,646,231 normalized matrices, selected 182,033 integral anchors through the cutoff, and evaluated 1,626,896 transported words. Every minimum lies at most at 57. Thus every attained value in the table lies within the exhaustive lower-bound search. The independent readback checker tests integral determinants using integer arithmetic, signed witness lengths, every projected coordinate, uniqueness of every source and target, eight lifts per source, per-file digests, and the combined cardinality.

## Consequences for genuine upper superlevels

The earlier 144-point computation e0d2706f3c439ac48434030adb76f42f0cc566b6 found 108 lifts of the base terminal sphere at distance 54 and 36 at 56. On the **entire preimage of the top two base ranks**, the consecutive signed counts from 53 through 57 are therefore 1,230, 108, 278, 36, 204. Both strict valleys survive joining the two parities. This concerns a specified proper subset of the level-4096 graph. Global adjacent inequalities require the other fibers. In particular, global descent from 54 to 55 requires a decrease of at least 170 on their complement; descent from 56 to 57 requires at least 168.

Every level-4096 matrix of signed distance at least 58 reduces to signed distance at most 52. This applies in particular to every diameter point, since distance 58 occurs (see 70ea7a5988a43f8f1df008bfafc21a18870ea36e). The bound of 52 for that superlevel is sharp: four signed lifts at 58 project to the matrices 1025 I and -1025 I at signed distance 52.

## Replay

Run `node geometry/check-4096-penultimate-lifts.mjs` for the integral witnesses. To repeat the exhaustive search itself, run `geometry/verify-penultimate-lifts-2048-to-4096.mjs` on each of its eight documented lanes. The raw JSON records preserve the 39 anchor searches and every individual integral witness. The complete all-modulus sphere-unimodality question remains open.
