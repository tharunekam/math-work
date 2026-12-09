# R2.H1: ambient form extension by affine fibers, without a global retraction

Paper integration plus one staged generic Lean lemma; neither is a native verdict. This advances the extension interface in notes/one-way-registered-period-comparison.md and notes/chart-only-off-diagonal-test.md. It replaces the global retraction hypothesis by the local ambient inverse already constructed in W863ChartInverse.lean. It does not assert that intrinsic harmonic forms or their donor comparison have been formalized.

## Constraint fibers in the actual projector atlas

Let A = HSpace n, P = HChartSpace d (as real spaces), m = 2k, and X the compact registered SmoothProj projector locus. Let E be the real normed space of continuous alternating m-forms on A with complex values and F the corresponding space on P. Suppose an intrinsic smooth form is given by chart coefficients beta_c on c.U for each registered Data d X, compatible under smooth transitions. This means that on overlaps beta_c = (coord_b composed with geom_c)^* beta_b, using the ordinary real derivative in the pullback. Choose a chart c_x centered at each x in X and p_x = c_x.coord x. Set T_x = D_R c_x.geom(p_x). Define the real-linear map L_x : E -> F by composition in every slot with T_x, and b_x = beta_{c_x}(p_x).

The required values of an ambient form at x are the affine fiber L_x^{-1}({b_x}), not a uniquely specified element of E. No smoothness of the choice x -> c_x is necessary. For any other chart b containing x, the chain rule on the open overlap gives T_b = T_x D(coord_{c_x} composed with geom_b); compatibility of beta gives the same identity on pullbacks. Thus satisfying this fiber is exactly satisfying all intrinsic chart pullback identities at x. In particular changing the chosen charts does not change the constraint sets.

## Local smooth solution

Fix x and one chart c around it. Apply W863ChartInverse.relative_inverse to obtain a smooth ambient coordinate extension H on a neighborhood of x, agreeing with c.coord on a relative neighborhood in X. Shrink to an ambient open O such that H(O) lies in c.U and the relative agreement holds throughout O intersect X, using continuity at x, openness of c.U and c.V, and the neighborhood equality. For y in O define

    alpha(y) = beta_c(H(y)).compContinuousLinearMap(D_R H(y)).

This is smooth of all finite orders on O by smooth pullback regularity (the coefficient beta_c only needs local smoothness on c.U). For any y in O intersect X and any chart b with geom_b(q)=y, on a neighborhood of q one has H composed with geom_b = coord_c composed with geom_b, because geom_b stays in X and O. Differentiating that equality and applying chart compatibility gives

    alpha(y).compContinuousLinearMap(D_R geom_b(q)) = beta_b(q).

This proves every local solution belongs to the chosen affine fiber at each y. This is stronger than merely agreeing at a point; equality of the pullback functions on the open parameter domain is what later permits exterior differentiation.

## Global smooth solution without a manifold-valued gluing step

Use the same partition-of-unity theorem already used in W863LocalExtension.extend_closed, but replace singleton constraints by affine fibers, and use all of E outside X. These sets are convex: if L_x u = L_x v = b_x, then L_x(a u+c v)=(a+c)b_x=b_x when a+c=1. Outside X the zero map is a local solution since X is closed. The smooth convex selection theorem glues the local solutions into a globally smooth A -> E map omega. This is the exact registered ambient form type. No global smooth map into X, no compatibility of chart inverse extensions away from X, and no global cutoff are required. Equivalently a finite partition on a neighborhood of compact X and a zero extension works, but the existing convex selection API is a closer fit.

Because every chart pullback of omega equals beta_c on the whole open c.U, exterior differentiation commutes there by extDeriv_pullback (the same theorem used in W863CoordinateExterior). If each beta_c is closed, the tangent closedness clause follows. If beta has fixed pure type (a,b) with a+b=m, a!=b, its chart coefficient scales by z^a conjugate(z)^b on rotated tangent vectors; the pullback identity gives the second ChartLaw clause. W863ChartTest.test_of_chart then implies the exact registered OffDiagonalTest, conditional on that staged factorization. This does not require omega to be closed off X.

## Formal implementation status

W863AffineFormGlue.extend_affine_constraints is staged. It is a generic affine-fiber version of W863LocalExtension.extend_closed, with the same exists_contMDiffMap_forall_mem_convex_of_local interface. The generic lemma only needs the local solutions; their construction using actual alternating-map spaces and local derivative regularity, overlap compatibility from intrinsic forms, and chart exterior derivative naturality still need Lean adapters. The de Rham comparison and harmonic representatives are separate obligations, as are singular-support lifting and divisor realization. No native compilation or stock acceptance is asserted. Active source-bound workflows are unchanged.

Pinned inputs at worker 452a4308e3ac374f0b7de58640ad1026102aaf35: W863LocalExtension, W863ChartInverse (blob as in this commit), W863ProjectiveAtlas 011b203e3e016cb07e393c8187a5f19d3f1f7216, W863ChartTest e6d58430f6c0d1e1528896a41142b18627e95c26, W863CoordinateExterior 96d410f12ef0133aaccb79465acf9591c1746773. The source of the registration's Law was read from W863TestRestriction 51b5c635e40439ff9091065eb2a71185c3470300. No new canonical statement comparison.
