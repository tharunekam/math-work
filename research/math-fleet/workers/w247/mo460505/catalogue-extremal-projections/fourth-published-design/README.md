# Four published designs give maxima 22, 24, 24 and 22

For each published Steiner 2-(66,6,1) direction design, choose thirteen directions and a Steiner triple system on them. Count how many of the 26 target lines occur as exact three-point intersections with one physical six-block. The maxima, in the Zagreb catalogue order followed by the new Banakh–Hetman–Ravsky design, are **22, 24, 24, 22**. Every exterior plane of a genuine (133,3,13) geometry needs 26 such matches in the complete direction design at an outside center. Thus none of the four designs, under any relabelling and regardless of ambient point symmetries, can be a point pencil of that geometry.

Banakh, Hetman and Ravsky's [Example 3.1](https://arxiv.org/html/2507.16009v5#S3.Ex1) specifies eleven base six-blocks under the group of order 20, the direct product of cyclic groups of orders 2 and 10. The three regular orbits have consecutive labels 0–19, 20–39, and 40–59; labels 60–64 form the five-point orbit, and 65 is fixed. Developing the bases gives orbit sizes 20, 5, 20, 20, 20, 20, 20, 4, 5, 4, 5. The union has exactly 143 blocks and all 2,145 point pairs once. Counting four blocks with six distinct pairwise intersections gives 51,680 complete quadrilaterals, different from all three previous designs. Recent context on its maximum intersecting families appears in [Adriaensen, Goryainov, Konstantinova and Krčadinac, section 3](https://arxiv.org/abs/2609.26607).

| Design | Pair orbits | 10-cycles | Disjoint 4- and 6-cycles | Candidate tests | Qualifying rows at 23 | Exact maximum |
|---|---:|---:|---:|---:|---:|---:|
| Zagreb 1 | 57 | 3,114,833 | 1,311,493 | 17,705,304 | 0 | 22 |
| Zagreb 2 | 57 | 3,127,003 | 1,297,150 | 17,696,612 | 22 | 24 |
| Zagreb 3 | 57 | 3,104,616 | 1,319,974 | 17,698,360 | 7 | 24 |
| Banakh–Hetman–Ravsky | 114 | 6,283,567 | 2,578,812 | 35,449,516 | 0 | 22 |

Candidate tests count 88,549,792 normalized seed occurrences before removing repeats. The Zagreb results retain the previously reported orbit counts. For the new fourth input, the displayed 13-set is {0, 3, 10, 18, 21, 27, 32, 33, 36, 39, 43, 45, 65} in the zero-based convention. The four missing lines are {10, 18, 36}, {18, 21, 32}, {21, 36, 45}, {27, 32, 33}. Adding them to the 22 catalogue three-secants gives 26 triples covering all 78 pairs. The threshold-22 run supplies this positive witness; only the search at threshold 23 is used for the upper bound.

## Completing the near-section search

The [two-pencil cycle argument](../README.md) reduces every target with at least 23 matches to this candidate list by choosing two directions missing no required line. A four-secant cannot occur: among four directions on an original block no target triple there could count as an exact three-secant, so all six pairs must lie on the at most three unmatched target triples. At most one of these triples can contain three of the four, while each remaining one contains at most two, accounting for at most five pairs.

A three-secant of the candidate direction set can be absent from the target line list. Its three pairs then use three distinct unmatched target triples. The earlier checker greedily accepted all accidental three-secants. For completeness at 23, count the original two-secants e. Their pairs have even degree at each direction, since the other pairs lie in catalogue three-secants. If e exceeds nine then more than three lines are needed. If e=0 the catalogue three-secants already give 26 lines. If e=3 these three pairs form a triangle and give a 25-match completion. At e=9 every catalogue three-secant must be accepted to reach 23. At e=6 first try to cover the six pairs by two target triangles. If this fails, try every single catalogue three-secant as an additional unmatched triangle, restoring its three pairs to the six-pair graph. Test the resulting nine pairs for a partition into three target triples. Any target with at least 23 matches now appears. If a thirteen-set has a better completion the program may report its higher maximum directly.

## Reproduction

Run `node prepare.mjs` to verify the group permutations and the fourth witness and to write the four direction tables and orbit representatives. Compile `search.c` with `cc -O3 -mpopcnt search.c -o search`. For i from 0 through 3 run `./search sets.txt pairs.txt hits-i.txt 23 i`, replacing i with the integer in both positions. The output counts and SHA-256 of every raw hit stream are recorded in `receipt.json`. The newest design has no qualifying hit. The normalized existing orbits are unchanged by the accidental-three-secant correction. The original three witnesses are preserved in the parent `census.json`.
