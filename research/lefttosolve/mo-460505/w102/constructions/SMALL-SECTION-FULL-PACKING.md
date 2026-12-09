# Full line-footprint packing in four-dimensional sections

Scope: all regular elementary-abelian translation witnesses with (v,k,m)=(2187,3,27). This is independent of the Bose constructive domains and of any additional automorphism. It is not a proof of the registered existence statement.

Use the notation of CAP-SECTIONS.md, WEIGHTED-CAP-SECTIONS.md, SECANT-MATCHING.md and HOST-SECTION-PACKING.md. There are 112 short cap directions, 109 vector hosts and total weight 108. For a four-dimensional vector space U with no contained host write n for its short count, b,c,d for host intersections of vector dimensions 2,1,0. Then b+c+d=109 and 3W=4b+c-40, so W=23+b-d/3. A four-space containing a host has W<=36 by the previously verified host-section bound.

**New conclusions.**
* Every four-space with at most six shorts has W<=36.
* Weight 38 in a four-space requires exactly ten shorts. Every projective plane inside such a section meets its short cap in one or four points.
* A three-dimensional section containing exactly three shorts has W<=34. In particular, weight 35 in any three-dimensional section requires a quadrangle of four shorts (a section containing a vector host has W<=30 already).

## Full footprints

For a crossing host H, PG(U intersect H) is a projective line with four points. Remove all short directions on it. Its remaining footprint has size 2, 3 or 4. Different crossing hosts have disjoint footprints, since each nonshort belongs to a unique host. This is stronger than merely matching the two-short secants: footprints of every line must pack simultaneously.

If n<=3, let y count selected two-short lines. Since y<=binom(n,2), each packing satisfies 3b<=40-n+y<=40, and b<=13. If n=4 and the cap is nonspanning, it is a quadrangle in a projective plane. A packing with b=14 would require y>=42-36=6, hence all six secants. Opposite secants meet in a nonshort point, which is forbidden. This case also has b<=13.

For spanning caps with n=4,5,6, choose four independent short points and carry them to the four projective coordinate axes by a linear isomorphism of U. Enumerate every extension of these axes by zero, one or two of the remaining 36 projective points, rejecting a set exactly when some projective line contains three of its members. This normalization is exhaustive; a nonspanning cap cannot have more than four points.

Two independent exact C++20 programs enumerate these normalized caps and reject a packing of fourteen lines in every one. The first generates all 130 projective lines as {a,b,a+b,a-b}, normalizes by the smaller little-endian ternary integer, and recursively branches on an uncovered nonshort point: either it is unused, or select one of the footprints containing it. The branch fails if fewer than 2k points remain for k footprints. It also fails if the number of remaining points is r and the union of all available size-two footprints has fewer than 2(3k-r) points. Indeed at least 3k-r of the selected footprints must have size two. Memoization is by remaining mask and k.

The independent program uses physical four-coordinate tuples, first-nonzero-coordinate normalization, direct cap checks, and enumerates all pairwise disjoint subsets of size-two footprints. For b=14 at least 42-(40-n) such footprints must be used. At each eligible subset it searches for the remaining footprints of size at least three, branching on an uncovered point. It does not use the first program's union-of-two-footprints pruning. In both recursions a pivot may be left uncovered exactly when the remaining cardinality permits that branch. Every feasible packing is thus in the search tree. Both programs deduplicate equal footprints; two nonshort points determine the underlying projective line, so this does not lose a packing.

Local executions, g++ -std=c++20 -O3, exit 0:

| n | normalized caps | first search nodes | independent eligible matching subsets | 14-pack successes (both) |
|---|---:|---:|---:|---:|
| 4 | 1 | 55 | 1 | 0 |
| 5 | 24 | 27431 | 1536 | 0 |
| 6 | 204 | 988241 | 111072 | 0 |

Published executed source blobs (read-back exact):
* small-section-full-packing.cpp: 0cae203989ec2e5d5eb67b24afdc0272cb947376, commit 5594e0bce79d59283255618aa598f527a2e5f286.
* small-section-full-packing-independent.cpp: f32aac6f4e89f817dd008b0095425d33582e0c12, commit 06f1b98d5c314d81a6e0e2e8526f1bb1ba065ecf.

Thus b<=13 for n<=6 in the no-contained-host case. Together with W<=23+b and the earlier contained-host bound, this proves the first conclusion.

## Consequences for large section weights

The earlier complete secant-matching relaxation (SECANT-MATCHING.md) bounds W<=38 and shows that the only potential W=38 tuples have n=5 or n=10 and no contained host. The new full packing eliminates n=5.

For a ten-point cap in PG(3,3), let N_j count its projective plane sections of size j. Since a projective plane cap has size at most four, j ranges from 0 to 4. Counting incidences with points, pairs and triples gives:
```
sum N_j = 40
sum j N_j = 130
sum binom(j,2) N_j = 180
sum binom(j,3) N_j = 120
```
Every triple spans a unique plane since the set is a cap. In particular N_3+4N_4=120, and N_2+3N_3+6N_4=180. Therefore N_2=6N_4-180>=0 and N_4<=30. Equality forces N_4=30, N_2=N_3=0, then N_1=10 and N_0=0. This establishes the second conclusion without any classification of ovoids.

Let R be a three-dimensional vector section with exactly three shorts. If W(R)=35, the forty four-dimensional vector extensions U of R have total weight 40*35+(108-35)=1473: every direction outside R lies in exactly one such U. None of these U can have W=38, since any three-dimensional subspace of a weight-38 section has one or four shorts. All U have W<=37. To reach total 1473, at least 33 must have W=37 (otherwise the sum is at most 40*36+32=1472). Each such extension contains at least seven shorts by the first conclusion, hence at least four outside R. Their outside portions are disjoint, requiring at least 132 shorts outside R, contradicting 112-3=109. The previous general W(R)<=35 bound now gives W(R)<=34. A section with at most two shorts has W<=24 from the individual weight cap, so every remaining W=35 section has exactly four shorts.

No exhaustive global cap classification, full construction, or Lean kernel acceptance is asserted. An exploratory all-cap extension and Python packing implementation timed out; neither contributes to the proof. The next independent subproblem is to bound four-space packings with a prescribed quadrangle section and three or four selected crossing lines inside that section.
