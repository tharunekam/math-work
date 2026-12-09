# R2.H1: simultaneous local pullback constraints and the germ adapter

Paper reduction and staged Lean source, not a native verdict. Extends the affine-fiber and chart-closed-pullback checkpoints at b7af82025879b87bb15dd21808f9e37fc266e558.

## Simultaneous constraints

For each chart c and p in its open parameter domain, put x=c.geom(p), T= D_R c.geom(p). In the real normed vector space of ambient complex-valued alternating j-forms impose the affine condition L_(c,p)(a)=beta_c(p), where L is precomposition with T in every slot. At x intersect all such fibers with c.geom(p)=x. Arbitrary intersections of convex sets are convex, so smooth convex selection requires no distinguished chart at x and no smoothness of chart selection. For x outside closed X the constraint is vacuous, with a zero local solution on X-complement. The local hypothesis is precisely a smooth ambient coefficient map on a neighborhood meeting every chart constraint there. It is not a claim that the local solutions exist absent compatible intrinsic coefficients.

The local adapter is elementary. Let H be a local ambient extension of the inverse of chart c, and g the parametrization of any other chart b. Near p with g(p) in the extension neighborhood, H composed with g equals the transition t to c. This is a germ identity on the open parameter domain, not just equality at one point. Thus

    H(g(p))=t(p),  D_R t(p)=D_R H(g(p)) composed with D_R g(p).

For any coefficient beta_c, the pullback of the local ambient candidate alpha(y)=beta_c(H(y)) composed slotwise with D_R H(y) along g is exactly beta_c(t(p)) composed slotwise with D_R t(p). Chart compatibility identifies the last expression with beta_b(p). No differentiation of the form coefficient itself is necessary for this identity.

To check the smoothness of alpha separately, in real bases of the two finite-dimensional parameter/ambient vector spaces, each coefficient on an ordered tuple of basis vectors is a finite sum of products of smooth coefficients of beta_c(H(y)) and j matrix entries of D_R H(y). The finite family of evaluations on ordered basis tuples is an injective continuous linear map on alternating forms (multilinearity expands every tuple); in finite dimension its inverse on the image is continuous linear. This gives an alternate route to C-infinity regularity, avoiding the currying adapter that is still native-rejected in the separate Stokes development. A Lean finite-basis/coordinate inverse proof is still required; there is no claim of native success or a repair of Stokes here. The argument includes j=0 (empty product).

The staged file proves the generic simultaneous-family selection, the germ pullback identity, and the actual chart-family specialization, conditional on local smooth solutions. Combined with the existing chart-closed-pullback theorem this would give an ambient OffDiagonalTest once intrinsic compatible closed pure-type coefficients and local smooth extension are available. The donor de Rham pairing, harmonic representatives, mixed Hodge lifting and divisor realization remain open.

Pinned API checked: Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, Mathlib/Topology/Algebra/Module/Alternating/Topology.lean, compContinuousLinearMapCLM, and Mathlib/Analysis/Calculus/FDeriv/ContinuousAlternatingMap.lean. Active checker inputs are unchanged. No new accepted theorem.
