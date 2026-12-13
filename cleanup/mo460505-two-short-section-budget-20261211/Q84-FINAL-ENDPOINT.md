# q=84, D=45: both final arithmetic rows excluded in the conditional W102 model

Conditional support for W102's regular elementary-abelian ternary translation model and common-host weight-21 reduction. Original model, construction and root ownership remain with W102 and earlier contributors. Pinned predecessor Q84-NINE-POINT-PENCIL.md at 62296ceba4f91f0fe9acd0b63b33d8c400e2c34b. The following exclusions, together with previous results, close the 164-row arithmetic relaxation of the q=84,D=45 endpoint, subject to independent owner review. They do not close q=84 at lower D, the other q values, the entire weight-21 case, or the unrestricted MO problem.

## 1. Split neither-labelled residual

Here U=4, Fs=Ft=9, xs=xt=0, ys=yt=6. Write S,T for the six normal singleton charts of each label; R for the three distinct neither-labelled residual charts (each has e=1); B for the remaining neither-labelled chart. These sets are pairwise disjoint. The projected-plane incidence values are 1 on S,T, 4 on R, 3 on B, and 0 or 2 elsewhere. The histogram is (21,12,84,1,3,0,0), ell=0. The two divisible defect sets S union R and T union R are nine distinct points each, hence three punctured projective rays through an omitted centre by Q84-NINE-POINT-PENCIL.md.

Normalize the first pencil A=S union R to centre e0 and directions e1,e2,e1+e2 or e1,e2,e3, according to its span rank 3 or 4. Choose every three-element R subset of A, setting S=A minus R. For each possible second centre q outside R, generate the 40 disjoint punctured lines through q. Include the distinct rays meeting R (there are one, two, or three); reject if any includes S. Complete to three rays using all choices of additional rays disjoint from A. This exhausts the second pencils with intersection exactly R, and T is their complement of R. Enumerate all 106 choices of B outside A union T. It does not matter if the second pencil can be counted more than once.

The odd point support O=S union T union {B}; the parity support Y is the symmetric difference of their orthogonal hyperplanes. Since ell=0 the fifteen dual lines are disjoint, |Y|=60 and every primal x satisfies |Y intersect H_x|=15+3v(x). Require slices 18 on S,T, 27 on R and 24 on B. Exact JS four-word masks and independent locally executed Python big-integer masks agree:

| First pencil rank | R choices | Second pencils counted | B extensions | Size 60 | All named slices |
|---|---:|---:|---:|---:|---:|
|3|84|17064|1808784|0|0|
|4|84|17298|1833588|61236|0|

Thus the split neither-labelled row is impossible. Source q84_split_neither.mjs at 6de345a714a87ef9ac1ddd7a85ab816258296093, blob 68abfcebc1a89be0908e54e144e53d50d1124f5c; independently executed q84_split_neither.py at 173374e941f426ed1ab2d8aad419248277ca0405, local blob 1c0664e81857b79f5b3d0db71f82f066d4e32f75 and SHA256 9f9d7a57fb29b3f7c4639d66525c7575d93eecdeab14569016c75db2048c1904.

## 2. Last concentrated mixed residual: analytic reduction

Here U=5, Fs=3,Ft=12, xt=0,yt=9; all three residual units are at mixed chart z. Write T for the nine normal pure t singleton charts and B for the five neither-labelled charts. Incidence v is 1 on T, 3 on B, 5 at z, 0 or 2 elsewhere; ell=1. The defect multiset f_t=1_T+3*1_z is divisible, so T is a distinct nine-point divisible set. It is a three-ray pencil of rank 3 or 4 with omitted centre p. There are precisely two exceptional projected planes, those sharing the unique intersection line. Every other plane P satisfies w_P=1+a_P, where a_P=|P intersect T| and w_P is the high incidence excess (Q84-HIGH-INCIDENCE.md).

Consider any nonexceptional plane P through z. Here w_P=3+|P intersect B|, so a_P=2+|P intersect B|>=2. By the generalized row-equality lemma (Q84-DEFECT-PENCIL.md), all three pair kernels coincide at z and the common row-equality line contains z and every T point in P: each T point forces equality of the three coordinates normal to t. Thus a_P<=3. If a_P=2, the fourth point on that line is neither-labelled or pure t with positive deficit, by the same lemma (it is normal, since z is the only residual). It is not in T and the only deficient pure t charts are T, hence belongs to B. But a_P=2 implies |P intersect B|=0, contradiction. Therefore a_P=3, |P intersect B|=1, and the line is exactly z plus three T points.

There are five planes through z, at most two exceptional. Each nonexceptional one uses three T points, and each T point belongs to exactly one projected plane. Hence exactly three nonexceptional planes through z, both exceptional planes through z, and the three row-equality lines exhaust T. In particular the unique double point c of the dual lines is in H_z, as both exceptional planes contain z.

If the pencil rank is 3, its projective plane H contains z (a row line contains two T points). H is not one of the fifteen planes, because it contains all nine T points which lie in three distinct planes. The three nonexceptional planes through z meet H in lines and the twelve others meet H at least in points. Therefore sum_H v >= 3*4+12=24. But H has the nine T points, z, and three other points with v<=3, so sum_H v<=9+5+9=23. Contradiction.

If the pencil rank is 4, a row line with three T points either contains two points of the same pencil ray, in which case it equals that ray and z=p, or meets the three distinct rays. The latter is impossible: the three images in the quotient by p have rank 3, but their collinear representatives have rank at most 2. Thus z=p. The remaining normalized configuration has three independent ray directions.

## 3. Last row: quotient and exact lift census

Normalize z=e0 and the directions d1,d2,d3 to the first three quotient coordinate axes. Let Y be parity support from O=T union B union {z}. The dual lines have exactly one double point c and otherwise no intersections; |Y|=58 and c is not in Y. For any x, |Y intersect H_x|+2*1_{c in H_x}=15+3v(x). Since c belongs to H_z, |Y0|=28 for Y0=Y intersect H_z. For each named direction d, the sum of the three named hyperplane slices is 3*|Y0 intersect K_d|+30 (each outside point annihilates exactly one of the three ray points). The corrected sum is 54, and c contributes six or zero according as c belongs to K_d. Therefore each of the three intersections has size 6 or 8, with c in K_d exactly when the size is 6.

The parity support Y0 in PG(3,3) is the full 40-point space xor the three named direction hyperplanes xor the hyperplanes of the active B directions, i.e. those whose lift multiplicities are odd. B excludes z and all nine T points, so its directions avoid the three named ones; active count k is 1,3,5. Let W be the span of the three named directions. If all active directions lie in W enumerate them there. Otherwise normalize one active direction outside W to e4 by an invertible map fixing W pointwise and enumerate the rest among the other 36 eligible directions. Lift the map fixing z to the ambient vector space. This exhausts the quotient possibilities, even with duplicated orbit representatives.

Exact local Python census:
- 59918 normalized active direction cases.
- 1214 with |Y0|=28.
- 248 with all three named intersections in {6,8}; all 248 have k=5 and tuple (8,8,8).
- All 248 have at least one eligible collision point c outside Y0 and all three named hyperplanes.

For completeness enumerate possible B direction multiplicities (0..3, parity given by the active set, sum 5), then every choice of distinct noncentre lifts (a,d), a in F3, for each direction. In this census only k=5 survives, hence each active direction has one lift and there are 3^5 choices per case. Construct the full 121-point parity support with the nine fixed T points, the five B lifts and z. Test size 58, then every eligible c in H_z outside Y, correcting all slices by twice its indicator. Out of 60264 lift choices, 5508 have size 58; there are 21384 (lift,c) candidates, and **none** has all nine corrected singleton slices equal to 18. This excludes the final concentrated mixed row.

Locally executed Python q84_last_lifts.py at 46b625c88e189697b1aade15fbfa7f035e1058cc, local blob 3bee9d7b45f55378f225446bfc56b5388bb36c68, SHA256 c9d24d279c503c0a9227a39c4fcb0a6d95ccf6ed6e95a48496d7f318c8bf63d8. The first quotient-only JS draft incorrectly asserted zero ray survivors; it was corrected at 9a486da3cc47ce4adabd2e449814f7d8d5c0d76a to the independently executed Python counts. The full lift search, not that draft or the quotient-only filter, is essential. Independent implementation of the full lift census and hosted/Lean formalization remain outstanding.

## 4. Independent recheck of the preceding three pure residual exclusions

q84_pure_orbits.py (local executed SHA256 a32ad2480970e52a85afac57cd7b54fe248e14a2f6d76f839bcf6c522e4ee364, blob c19c8c6864bab48506da3fce49b72a1e85bfbe68, commit 0b1202bc584061993c9812727d26485cc9e38627) independently rechecks the two pure split and the concentrated pure v4 rows using Python integer masks and a smaller exhaustive orbit cover. If the fixed pencil has vector span W of rank r, choose j representatives of B that extend W to span(W,B); map them to e_r,...,e_(r+j-1) while fixing W pointwise. All remaining B lie in that enlarged span. Enumerate all j=0..5-r, all remaining distinct B outside the pencil and fixed points, and the original necessary named slice tests. This is a covering normalization, not a claim of unique orbits. For v4 the distinguished z belongs to W and is fixed.

Counts per (rank,mode,j), as (total,size60,centre,all named):
(3,pure,0)=(1,0,0,0); (3,pure,1)=(4060,0,0,0); (3,pure,2)=(5995,2454,663,0);
(3,v4,0)=(0,0,0,0); (3,v4,1)=(27405,0,0,0); (3,v4,2)=(215820,66884,11637,0);
(4,pure,0)=(31465,0,0,0); (4,pure,1)=(221815,71577,11286,0);
(4,v4,0)=(169911,0,0,0); (4,v4,1)=(5989005,1735254,295620,0).
All three prior exclusions are independently computationally reproduced (not independent owner review).

## 5. Native receipt for prior mixed quotient module

Exact repaired run 49052738193 job 150885382855 succeeded, artifact name identifies source head 8b8d93f73d3108365854b3519f1c3269076c825f. Q84MixedQuotient.lean blob a47f7a2a38ef6967f220fd64c6fe3d5c05efd455, SHA256 c75c3ee352a7f61226e13b97ab8dc0069c09763272bb9c7d878ca6af485fcb41. Actual compiler logs list data3_exact, data4_exact, rank3_certificate and rank4_certificate each depending only on propext. Artifact 16650925520, 6296 bytes, sha256:f5cb698cadfb72236828e236e464fdb738bbc2d76bb6bae72f1c65c5e529ec65 agrees with upload log; ZIP not independently extracted. This is the earlier mixed split quotient certificate, not a Lean proof of Sections 1-3 or of the complete geometry.

No root filing or self-review; no change to constructive reservations. Independent owner review and full formalization required. Conditional consequence: q=84 now has D<=44 if all the preceding arithmetic and geometric reductions and new censuses are validated.

## 6. Independent affine lift check, compressed to 744 cases

Use the affine dual chart outside H_z: normalize y0=1 and identify the remaining coordinates y with F3^4. The nine T points contribute odd parity (one annihilation per ray, three rays); z contributes none. The five B lifts (a,d) therefore give the affine support as the complement of the xor of five affine hyperplanes d dot y + a=0. Its required size is 30. The quotient intersections were all eight, and c is outside all three named direction hyperplanes. Hence the nine singleton slice conditions require exactly ten affine support points in each of the nine coordinate slices y_j=t, j=1,2,3, t in F3.

The independent Python implementation q84_last_affine.py uses last-nonzero normalization of projective representatives, not the first-coordinate normalization in q84_last_lifts.py. It regenerates all 59918 quotient cases and independently reproduces 1214 centre and 248 ray passes, all with five active directions, all three slices eight, and direction span rank four. Translation y -> y+u can set the constants of any four independent affine hyperplanes to zero, since their direction matrix is invertible. This preserves support size and permutes the three parallel slices for each named direction, so the equal-slice condition is invariant. Thus only three choices for the fifth constant need be checked per case. The code chooses a maximal independent subset and tests the remaining constants. Exactly 744 normalized lifts, 68 of size 30, zero with all nine slices of size ten. This is an independent confirmation of the full last-row exclusion and a substantially smaller future Lean certificate.

Executed local source q84_last_affine.py, commit 96d55cb4da33affff3e3d21a51aa007d7619ecfe, blob c364108058aac09bcf5ade289322e22b80fa8a5b, SHA256 33ab61c2fc6184a850001e0247ed3b88fce4ea2adc94d1835e1e3bdf7e29f9a8. Both new rows and all three previously pending pure rows now have separate computational implementations. Independent owner review of the mathematical reductions remains required; none of these new geometry arguments or lift searches is Lean accepted yet.
