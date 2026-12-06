# Six representatives for the single saturated invariant section

Conditional on the regular ternary translation model (2187,3,27) and an order-three linear automorphism of Jordan type (3,3,1). This is independent of the reserved constructive intervals. It neither solves the registered existence theorem nor asserts a Lean verdict.

Use CHART-NORMAL-FORM.md, LAYER-PACKING.md, TWO-SATURATED-SECTIONS.md and the stronger two-section weighted-incidence obstruction at c8070f0ff9d7908496b49bcfe6a006f0c4c64151. If a saturated section exists, a height shear puts it at h3=0. Its four layers have sizes (6,6,3,3) in some order. The previous catalogue has 180 entries after independently translating the two size-six layers and fixing the quadrangle to one of three representatives.

## Commuting linear transformations

Write coordinates as (a,z,j,t), where a,j,t are two-vectors and z is a scalar. Then g(a,z,j,t)=(a+j,z,j+t,t). In addition to the previously used maps (a,z,j,t)->(a+R t,z,j,t), there are the invertible maps

    (a,z,j,t) -> (M a + u z + P j + R t, s z, M j + P t, M t),

where M is invertible, s is nonzero, u is a two-vector, and P,R are arbitrary two-by-two matrices. They commute with g by direct substitution, preserve the zero-height section, and preserve H. Restrict to (M,u,s) preserving the fixed quadrangle Q. On the zero-height exterior points the action of u and s is irrelevant. Each eligible M has at least one such extension; the exact counts of eligible M are 4,12,8 respectively for the three Q's. Every P and R is allowed, as these maps fix H pointwise when M=I,u=0,s=1.

For each transformed physical orbit, normalize its t representative to the designated chart direction, and recover its orbit label from the explicit 81-point chart partition. To normalize the two six-layers, translate each by its least-mask common A-translation. Retain *every* shift attaining the least mask, since equal minima may induce different shifts on the other two charts. Two independent shifts uniquely prescribe R. These operations are equivalences of the full ambient geometry, not just of the four-layer relaxation.

## Exact orbit partition

Under these transformations the full 180-entry catalogue splits into six classes. In chart order (0,1),(1,0),(1,1),(1,2), the representative bit masks (using label number 9v+c with the existing two-coordinate ternary encoding) are:

| Q | Representative mask tuple | Class size |
|---|---|---:|
|1,3,9,13|3154449,2753569,67117312,16781440|18|
|1,3,10,14|3154449,2753569,67117312,16781440|54|
|1,4,10,13|3154449,2753569,67117312,16781440|18|
|1,4,10,13|2433033,16778368,2687752,67109889|36|
|1,4,10,13|2756641,33562632,2368530,264320|36|
|1,4,10,13|4210720,8389136,950275,2392594|18|

Thus every putative geometry with at least one saturated section is equivalent to a cap extending one of these six explicit partial caps. It is not necessary to exhaust 180 individual normalized sections. No equivalence under transformations beyond the stated group is assumed. This does not address the case with no saturated sections.

Two exact replays agree. The first uses a graph traversal with all eligible M and the four elementary P matrices, together with exact normalizing R shifts. The second independently enumerates all 81 P and all 81 R for every eligible M from each displayed representative, transforms actual orbit points, and intersects with the normalized catalogue. Their resulting classes cover all 180 entries without intersection; the complete membership lists appear in their output. Both share the already independently checked physical catalogue generator.

## One-saturation is not excluded by cap completeness alone

The first representative has an explicit complete 112-point cap extension with exactly one saturated section, with fixed quadrangle 1,3,9,13. Its nine section sizes in lexicographic height-functional order are 56,26,50,23,20,35,53,32,47. It is invariant under g, and its pair secants cover all 981 complementary projective directions. Therefore completeness, blocking, and the one-saturation restriction by themselves are not enough.

However, this cap has an exact weighted-incidence contradiction. In the ternary seven-coordinate encoding, take normals 4,5 with multiplicity 1, and 250,274,297,895,904,910,1137,1139,1150,1151,1155,1157,1379,1385,1390,1393,1399,1402 with multiplicity 3. Include all three images of each resulting hyperplane under g, with multiplicity, even if some coincide. There are 168 hyperplanes in this multiset. Every one of the 112 cap points lies in exactly 33 of them. Any nonnegative cap weights satisfying the model must have total 108 and hyperplane weight at least 24. Summing over this multiset therefore gives

    4032 = 168*24 <= 33*108 = 3564,

a contradiction. The certificate is stronger than an invariant-weight obstruction: it applies to arbitrary nonnegative weights on this exact cap. The normal list was discovered with linear programming, but the proof checks only exact ternary dot products and integer incidence counts. All 112 points and the certificate are in the standalone verifier. This excludes this complete cap, not its whole saturated-section class.

## Immutable evidence

- Generator traversal: verify-single-section-centralizer.mjs, commit 1b8e633d6a40c5b5bf4ade7d19db9a3d70f43acd, blob ef05ee8f36ceb0dd3a565eac34b24d67897a6f2f.
- Independent full-matrix replay: verify-single-section-centralizer-direct.mjs, commit 43d6992e87a4ae108add0c581b60cecc2d6914c4, blob 56150e838a8dbb430f72cd151a876ccdc6baf3b5.
- Complete cap and exact weighted-incidence certificate: verify-one-saturated-cap-certificate.mjs, commit 537280e9d7b3afdad71a83b51843f5d88a12c82f, blob 3342e8abc96c8c6f931f88742df52990e152c08e.

All three JavaScript replays completed and all three remote blobs were read back against the executed source text. The independent Python LP discovery returned a lower bound 1344/11, and its dual was rationalized to the integer certificate above; no numerical solver is part of the proof.
