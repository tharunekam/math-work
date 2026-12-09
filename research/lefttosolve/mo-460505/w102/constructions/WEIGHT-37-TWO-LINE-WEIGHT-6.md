# Weight-37 two-exceptional-line slices have weight at most six

Scope: the regular elementary-abelian ternary translation model at (2187,3,27), not the unrestricted existence theorem. Inputs: WEIGHT-37-EXCEPTIONAL-PROJECTION.md (f43fd9daeb8e9661dfea9fa549de4c0ea667ddc2), WEIGHT-37-NO-THREE-DISJOINT-HOSTS.md and the relaxed tangent-score census cited there.

**Theorem.** In the remaining W(U)=37 solid configuration, every exterior slice has weight M<=6, including the four slices with two exceptional lines. In every two-line slice, every pair of exterior positive weights has sum at most four, even if the two exceptional lines intersect.

The nine clean slices already have M<=6 by the earlier tangent inequalities. We prove the same bound for two exceptional affine lines, whose directions have opposite quadratic signs in the ten-cap solid U.

## Exhaustive normalization of the exceptional lines

Use the quadratic form Q=2*x1*x2+x1*x3+x1*x4+x2*x3+x2*x4+x3*x4 on F3^4. Label a physical vector by its base-three integer x1*27+x2*9+x3*3+x4. The ten-cap consists of the isotropic projective points. A direct enumeration of all invertible matrices with columns among the twenty nonzero isotropic physical vectors, retaining those with Q(f(x))=c Q(x) for all 81 x and c nonzero, gives 2880 maps. The orbit of the direction a=4 comprises all 30 nonshort projective directions. Thus any ordered pair of opposite-sign exceptional directions can be normalized to a=4 for the first. The other must then have Q-value 2.

Translate the first line to the origin. For a second direction b, its offset is defined modulo the span of a,b (translations along a preserve the first line, and translations along b preserve the second). For the 15 choices of b there are nine cosets each. The 96 linear maps fixing the first projective direction partition these 135 normalized pairs into the following seven orbits. The verifier checks coverage, disjointness and preservation of Q up to a scalar directly on all physical vectors. No unverified transitivity assumption is needed.

| b | offset | orbit size | intersect? |
|---:|---:|---:|---|
|5|0|3|yes|
|5|9|12|no|
|5|36|12|no|
|11|0|12|yes|
|11|1|24|no|
|11|27|24|no|
|11|28|48|no|

## Weight and tangent-bin constraints

Let r(x) count exceptional lines through x, and F_s(j) count exceptional lines contained in tangent bin j for the tangent functional at s. All exterior positive supports are affine caps with nonshort pair differences. Weights are in {1,2,3}, pair sums at most four except possibly a pair containing the common point of both exceptional lines and another point on either line, whose sum can be five. In the intersecting case the common point is necessarily positive, since its incidence multiplicity is at least two. These facts follow from the earlier collision inequalities and uniqueness of nonshort ownership.

Let B_s(j) be the exterior weight in the bin. Write T'=sum_s min_j(B_s(j)-F_s(j)). The previous exact tangent equation gives h<=11-3M+T', where h counts crossing secant planes. In a disjoint-line slice, the earlier relaxed cap census has max T=12,13,15,15 for M=8,9,10,11 respectively and no larger weights; T'<=T excludes M>=8. For intersecting lines, the previously proved 2h+3M<=24 excludes M>=9.

It remains to test M=7 in all seven orbits, and M=8 for the two intersecting orbits. The new executable performs this finite census, enumerating caps in increasing coordinate order with all pair differences nonshort and no affine collinear triple. In the intersecting case the required common point is zero; in the disjoint case one can translate a positive support point to zero to enumerate the cap, then translate back by all 81 vectors, deduplicating the full 81-entry weighted arrays. All positive weights with the required total and the pair inequalities are included. The disjoint-line enumeration can discard T<10 before translation since h>=0 at M=7 requires T'>=10. The code independently verifies that every remaining marginal candidate has M=7 and h=0. In particular M=8 is impossible before any covering test.

## Point-demand obstruction, without a cover search

For each remaining candidate M=7,h=0, all actual hosts contributing to the slice are singleton short-direction affine lines, apart from the two exceptional lines. Their number is L=M+25=32. All ten tangent inequalities are tight, because T'=10 and 11-3M+T'=0. Consequently the exact tangent-bin line quota is
    L_s(j)=B_s(j)-F_s(j)-min_l(B_s(l)-F_s(l)).
The exact multiplicity required at point x from the real singleton lines is
    D(x)=1+3w(x)-r(x).

Enumerate the 270 affine lines parallel to the ten shorts (27 per direction). A line is available only if all three of its points have positive D and its corresponding tangent-bin quota is positive. Distinct hosts cannot use the same affine line in this slice: two common physical affine points would span a two-dimensional vector intersection. Thus if fewer than D(x) available distinct lines contain any x, no covering can exist. The verifier finds such a point in **every** marginal candidate:

| b | offset | M=7 marginal candidates | point-demand obstructions |
|---:|---:|---:|---:|
|5|0|320|320|
|5|9|220|220|
|5|36|220|220|
|11|0|400|400|
|11|1|52|52|
|11|27|52|52|
|11|28|212|212|

There are 1476 distinct normalized weighted arrays in this table. All fail a single point-demand count; no recursive exact-cover search is necessary. This excludes M=7, and the earlier marginal and finite tests exclude all higher M.

Finally, if a pair of weights sums to five, one weight is three and the other two. At M<=6 this leaves at most one other unit-weight point. For M=5, the ordinary tangent score T is zero (two support points cannot meet all three bins). For M=6, the support has three points, and each tangent minimum is at most one, so T<=10; more sharply, if a tangent minimum is positive, the three points are in three distinct bins and their vector sum is annihilated by the tangent functional. The sum is nonzero by the affine cap property. Exactly four tangent kernels contain any nonzero nonshort direction, and just one contains any nonzero short direction (the ten-cap tangent incidence counts). Hence T<=4. Since T'<=T, h<=11-3M+T is negative for both M=5 and M=6. This proves the pair-sum strengthening.

## Reproduction

The first physical-coordinate C++ replay enumerated all unnormalized disjoint-line supports, and the separate intersecting replay fixed their common point; each found exactly the listed candidate counts and every cover rejected at the initial demand check (756 disjoint + 720 intersecting). The separate orbit calculation used explicit Python tuple arithmetic and returned the same orbit sizes. The published independent combined verifier instead uses fixed-zero support enumeration, complete translations and direct point-availability counting; it reproduces all seven rows without a recursive cover solver.

Command: g++ -O3 -std=c++20 two-line-weight.cpp -o two-line-weight && ./two-line-weight. Both compilation and execution exited zero. Published source commit 0b9a94fa57f48f9f81fc895e650a09b8f5cff03c, Git blob 496587d83f53156851160a1b2a4805cf31838f81 (equal to local executed blob), SHA-256 5259015a1d7e79c2444ce40efb8f3619e3949d7825b153d39a6bc0215e326cc2. The first replay's disjoint source SHA-256 was 304b9e6f19d373eb3ef865f3fe1a7ccd4bbd28a9418e5f415ae3e3c23b6e3464; the intersecting source was 52b49903b39713b61bfb0fba3870b1d0d2298c3e34828aa7ec47637493f78179. Those exploratory sources are not required for replay of the published result.

This does not exclude W(U)=37: in particular locally compatible M=6,h=1 and M=6,h=2 multicovers exist in the relaxation. Global compatibility between the exceptional slices and the fourteen distinct crossing secants remains necessary. No new Lean-kernel result, root solution or constructive reservation change is claimed.
