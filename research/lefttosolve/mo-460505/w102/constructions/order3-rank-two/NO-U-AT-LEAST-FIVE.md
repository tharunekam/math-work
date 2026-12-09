# Partial companion covers and global label compatibility exclude U>=5

Scope: regular F3^7 translation witnesses at (2187,3,27), residual Jordan type (3,3,1). This consolidates the earlier local NO-LARGE-GROUP-WITH-TWO-OUTSIDERS.md and NO-U-AT-LEAST-FIVE.md archive with their now-published exact executable sources. It is conditional, not the registered existence theorem.

Inputs: AFFINE-COMPANION-PLANE-ORBITS.md, EIGHT-STABILIZED-QUOTIENT-CLASSES.md, DISTINCT-STABILIZER-CROSS-CORRELATION.md, COMPANION-LABEL-CAPACITY.md, NO-U-EIGHT.md, and STABILIZED-PROJECTION.md. By FIXED-POINT-LINE-DOUBLE-COUNT.md and NO-Q1.md, only q=0 remains in the residual Jordan type, so we need exclude U=5 (U=8 was already excluded). The proof below also proves the earlier U<=4 bound without those two newer q-exclusions.

## Partial companion constraints

For a U-orbit at stabilizer s with generator b+iota(f_s), its three companion fixed-plane projections to V/H shift by i*f_s in the J-coordinate. For each companion, distinct U-orbits give disjoint exterior images: if a projected point is shared, align physical points by translating by H; the resulting invariant planes share the entire exterior point orbit, a noncollinear triangle, hence coincide. Thus for any signed leading label l, there are at most three occurrences across all U-orbits, and two different stabilizers sharing l have f_s-f_t parallel to l (otherwise their affine slot functions collide at one of i=0,1,2). At one stabilizer, the total occurrences of l and -l are at most three: each point cycle consumes one distinct g-orbit of quotient pair directions in E/s with projective J-coordinate [l], of which there are exactly three. This applies to repeated labels as well.

Fix a U-plane P at s. Normalize P/s to any of the eight pinned affine-centralizer classes. The direction of another stabilizer t in V/s is one of the four projective directions (a,b)=(1,0),(0,1),(1,1),(1,2). Apply the common chain transformation (x,y)->(b*x-a*y,c*x+d*y) with (c,d)=(1,0) if a!=0 and (0,1) otherwise. Delete the last digit of the second chain, obtaining W=V/(s+t). Enumerate every union B of three of the 72 exterior g-cycles in W: 59,640 choices per row. Require disjoint companion slots, all cross-correlations with A (the projected P) in {0,1,3}, and noncollinear common triples modulo H, as in DISTINCT-STABILIZER-CROSS-CORRELATION.md.

A projected common triple may not recur for two shifts in A or B. Indeed, in the plane stabilized by s the triple determines at most one s-orbit of geometric lines (STABILIZED-PROJECTION.md). Align the corresponding physical line by a translation along s. Two planes stabilized by t that contain the same line L must both contain L+t, six distinct points, so coincide. This also proves that two distinct candidate translation orbits at t must not reuse a common A-block. Here the line is long and t is not a direction of its support, so L and L+t are disjoint. The same argument with s,t interchanged handles repeated B-blocks.

Lift each B cycle to V/t, using all nine normalized missing-digit choices for its three orbit representatives (one common missing-coordinate translation is immaterial). Require 36 distinct projective pair directions, affine rank at least five, and no fixed projective pair direction (a fixed direction would preserve its unique pair, but neither endpoint is fixed). Record direction-orbit mask D, common A-block mask C, and projected slot mask S. For several different translation orbits at t these three masks must be pairwise disjoint, by the Sidon direction-disjointness theorem, preceding block argument, and companion slots. These are necessary constraints only.

## No triple group with two outsiders

The exact 32-row partial packing search covers 1,908,480 projected unions. It gives no four-pack in any row, and no triple pack with one equal-label quotient and two distinct-label quotients. Two equal-label quotients in a triple are impossible independently by the 12 available g-direction orbits in E/t: they use 6+6+3>12. The ONLY rows allowing a triple of distinct-label quotients are classes 1 and 2, normalized t-direction (1,1) or (1,2). These four rows have 1,161 distinct candidate masks each. Thus a group of four cannot coexist with another stabilizer, and any outside plane P seeing a triple group at t is class 1 or 2 with an opposite pair not parallel to f_t-f_s.

The slope rule forbids both signs of that opposite pair's projective direction in the triple group. Its nine label occurrences therefore exhaust the capacity three in each of the three other unsigned directions. Any further outside plane Q must also have class 1 or 2 and its opposite pair in the SAME forbidden unsigned direction. If Q has the same stabilizer as P, the four occurrences exceed capacity three. Otherwise P and Q share both signs and their stabilizer difference must be parallel to this opposite pair. In the normalized class 1 or 2 representative this is direction (0,1). The single-plane cross table for that row allows only {3,4,5} or {6,7,8} (encoding x+3y); neither contains both labels 3 and 6. This is already a contradiction using the weaker published NO-U-EIGHT.md correlation replay. Hence a triple group has at most one outsider.

For U>=5 every group has size at most two. The exact companion equations and U=8 exclusion leave U=5, group sizes (2,2,1) or (2,1,1,1), and U=6, sizes (2,2,2), subject to the quadrangle type. In these patterns there are at least three distinct stabilizers, so by DISTINCT-STABILIZER-CROSS-CORRELATION.md all quotients have distinct labels (classes 0,1,2,3,6).

## Global label table and exact graph

For each of these five classes and four directions the same projected/lifted search retains every distinct single leading triple and every unordered multiset of two leading triples whose candidate masks D,C,S are disjoint. It produces the following counts in direction order (1,0),(0,1),(1,1),(1,2):

class 0: singles 2,2,4,2; doubles 0,0,2,1.
class 1: singles 7,2,6,6; doubles 11,0,15,15.
class 2: singles 7,2,6,6; doubles 11,0,15,15.
class 3: singles 7,2,2,0; doubles 10,0,0,0.
class 6: singles 2,2,2,1; doubles 0,0,0,1.

There are 56 possible signed three-label subsets and 1,512 unordered double multisets satisfying the per-stabilizer unsigned capacities. For a first physical triple A and group B at another stabilizer with difference direction d, enumerate all 48 invertible 2-by-2 matrices M over F3. The SAME M must map A to the representative labels and d to the normalized row direction. Apply the row's second coordinate change to M(B); the resulting triple or double multiset must be retained by that row. A genuine geometry supplies such a normalization. Allowing independent first-plane normalizations for different groups only enlarges the candidate domain. For groups A,B require this directed condition separately for every triple of A against the whole B group and every triple of B against the whole A group. Require signed total at most three and common-label slope condition. This gives an undirected graph for each of four projective directions, with 230 ordered single-single, 326 single-double, 326 double-single and 2 double-double edges.

Any three distinct f_s are noncollinear by the short quadrangle cap condition, hence affinely normalize to (0,1,3) in x+3y encoding; four f_s in q=0 normalize to the square (0,1,3,4) by COMPANION-LABEL-CAPACITY.md. Place the unique double group at 0 by a square symmetry. Check all pairwise graph edges and total signed capacities. All three patterns (2,2,2), (2,2,1), (2,1,1,1) have zero surviving assignments. The first two fail even at the first graph frontier, the last has 12 first-step choices and none at the next. Thus U<=4, and in q=0 the orbit equations give U=2. In particular, with q=1 and q=2 now excluded by separate arguments, the residual (3,3,1) case necessarily has q=0, U=2, A_0=2, B_0=r=0, and each (A_i,B_i), i=1,2, is (2,0) or (0,3).

## Exact executed sources and receipt

The two JS source files and Python global checker were recovered from the prior local verification archive, rerun on 2026-12-09 UTC, and published with Git blob hashes identical to the archived executed bytes.

- companion-partial-packing.js, commit 0a5774f67dc0d8f2dafbb5e7d88957362091e346, blob b94f6a7e5cb91e732eae73b95b1febec896ec063.
- pair-label-pack-tables.js, commit 7ee83b8a7e497920333fc717627089881daa9680, blob f87850be751cd40e8feb17d4cfb7dc3e1fe8b18f.
- pair-label-global.py, commit 396e0b90c75fa4e9021246b669133686e73fefa9, blob 40fcdc75bcefd28d8e8ec618f21ea3c70e983a29.

Commands, from this directory:
    node companion-partial-packing.js > companion-partial-packing.json
    node pair-label-pack-tables.js > pair-label-pack-tables.json
    python pair-label-global.py

All completed with exit zero and output byte-identical to the original archives for the two JSON tables. Expected SHA-256 of the first JSON is 3fa1810e289eb08fa4fcd18c30f3f574b5f48dca667f5966a321fd9a4e796113; second is 36d794ce0654d1f61b95df842cd1b3208f3454f0b7674a1f4fa4af9daa5122b1. The independent physical C++ table implementations and second Python forward-normalization checker also completed in the prior run and are preserved in the local w102-partial-companion.zip archive; these independent files have not yet been uploaded. The exact published sources suffice to replay every finite screen above. No local Lean kernel, unrestricted root result, or upstream submission is claimed.
