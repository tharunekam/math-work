# Weight-37 solids must have a ten-point short cap

Scope: all hypothetical regular elementary-abelian translation witnesses at (v,k,m)=(2187,3,27). No Bose-root or extra symmetry assumption. This is not a resolution of the registered existence statement.

**Theorem.** Every four-dimensional vector section with weight 37 has exactly ten short directions. Each of the ten has positive weight. Consequently every three-dimensional vector section inside it has weight at most 31. In particular every four-space containing a three-space of weight at least 32 has weight at most 36.

## Exhaustive fourteen-line obstruction

Use the notation of CAP-SECTIONS.md, WEIGHTED-CAP-SECTIONS.md, SMALL-SECTION-FULL-PACKING.md and NO-WEIGHT-38-TANGENT-MARGINALS.md. If U has W=37, it contains no vector host by HOST-SECTION-PACKING.md. Write b,c,d for the numbers of hosts meeting it in vector dimensions 2,1,0. Then W=23+b-d/3 forces b>=14. Each crossing line has a footprint consisting of its nonshort points. Different crossing lines have disjoint footprints, because a nonshort belongs to exactly one host. Each footprint has size 2,3 or 4. It therefore suffices to exclude a packing of fourteen footprints on every cap with 7,8 or 9 points; n<=6 is already excluded in SMALL-SECTION-FULL-PACKING.md. A spanning cap can be normalized to contain the four coordinate axes. A cap with at least seven points spans since a projective plane has cap size at most four.

Two separate exact C++20 implementations generate all normalized spanning caps by adjoining subsets of the 36 remaining projective points, rejecting every collinear triple. The first uses little-endian ternary arithmetic, enumerates all 130 lines as {a,b,a+b,a-b}, then recursively branches on a remaining point with fewest available footprints: either choose a footprint covering it or discard the point. With r remaining nonshort points and k required footprints, at least 3k-r of the chosen footprints have size two; their disjoint union needs at least 2 max(0,3k-r) points in the union of available size-two footprints. This necessary pruning and a failed-state cache do not omit any packing.

The independent implementation uses physical coordinate tuples, first-nonzero-coordinate normalization and a separate cap test based on the two other points of each secant. It first enumerates all disjoint size-two footprint subsets of size at least 42-(40-n), the necessary minimum for a fourteen-pack on 40-n nonshort points. For each subset of j edges, it searches for 14-j disjoint footprints of sizes at least three on the remaining points. It does not use the first verifier's memoization or its size-two union bound in the tail search. All possible solutions have a size-two subset visited by this search.

Results (normalized caps, not isomorphism classes):
| n | caps | 14-pack successes (both) | eligible subsets tested by second |
|---|---:|---:|---:|
|7|712|0|2338416|
|8|890|0|15114368|
|9|144|0|30191616|
|10|24|24|3618|

The first verifier visited 49,223,615 recursion nodes. The positive ten-cap rows are a useful control: these are partial footprint packings, not geometry witnesses. Both programs independently enumerate 1, 24, 204 normalized caps at sizes 4, 5, 6, and no caps above ten. The lower-size packing exclusion is the existing result, not retested here. Thus any W=37 solid has ten shorts.

## All ten weights are positive

By the elementary plane moment argument in SMALL-SECTION-FULL-PACKING.md, the ten-cap in PG(U) has exactly ten tangent planes (one at each short) and thirty four-short planes. Let R_s be the tangent plane at s. Each crossing line in U meets R_s at least once, so the b>=14 distinct crossing lines give at least fourteen projective incidences in R_s. There are only twelve nonshort points in R_s and each is incident with at most one crossing line, since their hosts are different. Hence at least two of these incidences are at s, so d(s)>=2. As d(s)=1 mod 3, w(s)=(d(s)-1)/3>=1. This argument does not require all crossing lines to be secants. Every three-space inside U has at most four shorts; the other six or more each have weight at least one. Thus W(R)<=37-6=31. The general W<=37 bound then implies W(U)<=36 whenever U contains a three-space with W>=32.

The only dimension-count possibilities at W=37 are b=14,c=95,d=0 and b=15,c=91,d=3: b<=15 by the thirty nonshort points and each footprint has size at least two. The latter is a perfect secant-footprint matching, but the three disjoint hosts distinguish it from the excluded W=38 case.

## Exact replay receipts

Both local commands compiled with g++ -O3 -std=c++20 and executed with exit status zero. The source blobs read back from their immutable commits exactly equal the locally executed Git blob hashes:
* solid14.cpp, commit 88de36e9418c0aba037a8552474ed3dcd833091f, blob a9c5ab8066ca7df4942b27f08eb29285cbf33b83, SHA-256 df2668616b0f60afbe1f2921e0d8c71d05fa012075814932b421e5a820f9963e.
* solid14-independent.cpp, commit 903de726d9a41b784ca48dc6bdfd8b65bc4e5591, blob 6b12b0edc04f28fca65c66dd4a30f791d9b031c8, SHA-256 5bcb801b95b9cb1f864a0cc1a81810dc8c7174188c392e43528ccd1ada3aa1c1.

No constructive search interval changed. No Lean kernel acceptance, root solution or upstream submission is asserted.
