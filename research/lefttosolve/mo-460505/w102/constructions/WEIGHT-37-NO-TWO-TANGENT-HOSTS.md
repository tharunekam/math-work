# Weight-37 solids: all hosts cannot meet the short cap

Scope: the regular F_3^7 translation model at (2187,3,27), not unrestricted geometry. This strengthens WEIGHT-37-SOLID-OVOID.md and reuses the independently checked weighted-cap census in NO-WEIGHT-38-TANGENT-MARGINALS.md.

**Theorem.** Every solid U with W(U)=37 has at least one host containing no short of U. For b=14,c=95,d=0 (host intersection dimensions two, one, zero), the crossing lines cannot consist of twelve two-short secants and two one-short tangents.

## Identify the all-short-meeting case

By WEIGHT-37-SOLID-OVOID.md, U has a ten-point cap O and thirty nonshorts. If all hosts contain a short of U, then d=0 and b=14. Let p and q count crossing lines with exactly one and zero shorts. The disjoint footprints use 28+p+2q nonshorts, so p+2q<=2. The remaining 2-p-2q nonshorts each belong to exactly one singleton-intersection host. Thus the number of hosts with no short in U is q+2-p-2q=2-p-q. It vanishes exactly when p=2,q=0.

Assume this case. Every singleton host meets U in a short, and every crossing host has one or two internal shorts.

## Exterior weight capacity

The exterior pair-capacity proof of SATURATED-SOLID-EXTERIOR.md applies without the saturation assumption: for any exterior short t, every host through t consumes at least one internal short and distinct hosts consume disjoint internal short sets. Consequently d(t)<=10 and w(t)<=3. The six collision clauses for a pair of exterior shorts in a common affine slice use only the ten-cap and the unique host of a nonshort direction. A common host resolving a collision must contain two internal shorts, hence is a secant-crossing host even in the presence of tangent-crossing hosts. For a weight-two point with k such hosts, its missing internal pair count is 3-k, as before. The prior argument and independent three-center enumeration thus give at most two weight-two points per slice; a weight-three point forces every other weight to be at most one.

Write M=W(E)-37 for the exterior weight in a five-space E containing U, and e for the number of its exterior shorts. The capacity bound gives M<=e+2. The five-space short incidence count in SATURATED-SOLID-EXTERIOR.md is n(E)<=113-2W(E)-a, where a counts contained hosts. Since n(E)=10+e, this gives W(E)-37<=105-2W(E)-a, or 3W(E)<=142-a. Thus W(E)<=47 and M<=10.

The positive support is an affine cap with every pair difference nonshort and at most two extra weight units beyond its cardinality. The old tangent census covers M<=9, but M=10 needs a new row. Two exact implementations enumerate supports of cardinality 8,9,10, assigning respectively two, one, or zero extra units in every possible way. Both use the same displayed ten-cap from NO-WEIGHT-38-TANGENT-MARGINALS.md, which its earlier complete classification establishes as the unique linear equivalence type. The first fixes zero, uses physical tuples, bitset compatibility and incremental bin counts. The second fixes zero and the nonshort physical vector 0011, uses little-endian ternary integers, a separate vector-list recursion excluding affine collinearity, and recomputes all scores directly. The second normalization is exhaustive by the previously checked transitivity on all 60 nonshort physical vectors.

| support | fixed-zero supports | normalized-pair supports | maximum T |
|---:|---:|---:|---:|
|8|174720|20384|15|
|9|46980|6264|12|
|10|10240|1536|10|

For each support size k, all fixed-zero weighted histogram frequencies multiplied by (k-1) equal the normalized-pair frequencies multiplied by 60. This is precisely the double-count ratio (choose one of the k-1 nonzero selected points and use nonshort-vector transitivity). The equality was checked independently on the full histograms. In particular T<=15 for M=10.

## Corrected tangent marginal inequality

In an exterior affine slice, let h count crossing planes (9 points each), L singleton lines (3 points each), and p_E the number of tangent crossing planes. Counting incidences gives 81+3M=9h+3L, or L=M+27-3h.

For each internal short s, choose a linear form a_s defining its unique tangent plane. Let h_s be the number of crossing planes whose direction is contained in that tangent plane; let h_s(j) count those lying in the affine bin a_s=j. Let L_s count the singleton lines parallel to s and L_s(j) the ones in bin j. Every other crossing plane meets the bin in three points, and every singleton line in another direction meets it in one. Thus, writing M_s(j) for its weight,
```
27+3M_s(j)=3(h-h_s)+9h_s(j)+L-L_s+3L_s(j)
3M_s(j)=M-3h_s-L_s+9h_s(j)+3L_s(j).
```
It follows that L_s>=M-3h_s-3min_j M_s(j). Each secant direction lies in no tangent plane, while every tangent line is in the unique tangent plane of its one short: the 13 lines through that short consist of nine secants and the four lines in its tangent plane. Therefore sum_s h_s=p_E. All singleton lines have short directions, so sum_s L_s=L. With T=sum_s min_j M_s(j), summing gives
```
10M-3p_E-3T <= M+27-3h,
h-p_E <= 9-3M+T.
```
Since h>=p_E, this right side is nonnegative. For M=7,8,9 the old exact table bounds it by -2,-3,-5; for M=10 the new table bounds it by -6. Hence M<=6. The old table for M=0..6 then gives 2(h-p_E)<=3(6-M), as in the saturated case.

There are 13 five-spaces containing U; every crossing host projects to exactly one direction of V/U. Their exterior parts partition the directions outside U. Thus sum h=14, sum p_E=2 and sum M=108-37=71. Summing the inequality gives
```
24 = 2(14-2) <= 3(13*6-71) = 21,
```
a contradiction.

For b=14 the remaining types (p,q) are (0,0),(1,0),(0,1); they have respectively two, one, one hosts with no internal short. The b=15,d=3 possibility has three such disjoint hosts. They require different capacity arguments; they are not excluded here.

## Receipts

Both new C++20 programs compiled with g++ -O3 -std=c++20 and executed successfully. Their full histograms agree under the exact double-count ratio, and the published source blob IDs match the locally executed bytes:
* ovoid-weight10.cpp, commit 40bf4e14d56faabd501997b69c46ed769c216c65, blob 03a4a11d41aaba2ae756296827377a70e1cc1bfc, SHA-256 6acaa327659a27a1088605e9a49042b3ac1a5d7c9986c3e5f0bf335e8d61018e.
* ovoid-weight10-independent.cpp, commit 6942827bd903d3a804ed08b84c8c1f15aab8f5d8, blob 81786083054292c4e4cead378c19dc5779fbfe1b, SHA-256 56e209b4e617776101d10d9bfb7da19c033f5a2d9140ea3881e691e7b92af3ca.

No Lean kernel acceptance, complete root resolution or upstream submission is claimed. No constructive reservation changed.
