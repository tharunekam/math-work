# R2.H1: realize a supported class by trivialization, not by divisor multiplicities

Paper proof / integration design only. No new native Lean acceptance. This addresses the divisor-realization gap in `notes/lefschetz-one-one.md` by giving a different route from the donor's *earlier* Chern-class and GAGA constructions. It does not prove the registered H1, the ordinary-support H2, or H3.

## Precise support lemma

Let Z be a smooth integral complex projective variety of complex dimension l=k+1. Write M=Z(C), oriented by its complex structure, and use rational singular (co)homology. Suppose alpha in H^2(M;Q) is a rational Hodge class of type (1,1). It suffices to obtain an algebraic invertible sheaf L on Z and a nonzero integer m with

    c1(L^an)_Q = m alpha.

No identification with the donor's codimension-one cycle-class map is required.

Choose a nonempty Zariski open V on which L is free of rank one (for example an open from a local trivializing cover meeting the generic point). Since Z is integral, V is dense. Its complement D=Z minus V is a proper closed algebraic subset, hence every component has dimension at most l-1=k; D may be empty. The analytic restriction of L is trivial on U=V(C). Naturality of the topological first Chern class implies

    res_U(alpha) = (1/m) c1(L^an|_U)_Q = 0.

Exactness for (M,U) gives a relative degree-two cohomology class lifting alpha. The required supported duality square is

    H^2(M,M minus D(C);Q)  -->  H^2(M;Q)
              | PD_D                 | PD_M
              v                      v
    H_(2l-2)(D(C);Q)       -->  H_(2l-2)(M;Q).

The horizontal maps are forget-support and inclusion, respectively. For a compact oriented manifold and closed triangulable subset, Poincare-Alexander duality gives the left vertical isomorphism (equivalently use Borel-Moore homology, which agrees with ordinary homology on compact D(C)). Thus PD_M(alpha) lies in the image of the rational homology of D(C). If D is empty, restriction is the identity and the class is zero.

This proves the paper-level support conclusion without computing a divisor multiplicity, choosing smooth hyperplane sections, or identifying any particular fundamental class with a Chern class. For a proper algebraic map p: Z -> X, the closed image p(D) has dimension <= k; functoriality of singular homology pushes the supported class through p(D). A finite union handles the separate resolved components; on components of dimension <= k retain the entire image. Equality in registered ordinary homology then supplies the required rational boundary in X. This route still requires a Hodge-type-preserving rational lift to the resolutions, not merely a complex filtered lift.

## Concrete finite dual-cell alternative for the support square

For a compatible finite oriented PL triangulation K of M with D(C) realized by a subcomplex A, use the cellular dual blocks of K in its barycentric subdivision. Write C for the union of dual blocks indexed by simplices not in A. This is a dual cell subcomplex: every coface of a simplex outside A is outside A. C is exactly the subcomplex of barycentric flags whose vertices are all indexed by simplices outside A.

There is an explicit strong deformation retraction of |K| minus |A| onto C: in barycentric-subdivision coordinates, erase the weights of vertices indexed by simplices in A, divide the remaining weights by their positive sum, and use the straight-line homotopy within the original flag simplex. This formula agrees on common faces, is continuous on the complement, fixes C, and stays in the complement since the sum of the outside weights is positive throughout. Thus the relative cohomology of (M,M minus D(C)) is computed by the dual cellular cochain complex relative to C.

In degree q the relative dual-cell cochains have a basis indexed by the primal (2l-q)-simplices of A. With orientations induced from M, dual cellular coboundary is primal simplicial boundary up to the usual degree sign; multiplying by consistent degree signs makes this a chain-complex isomorphism. This gives H^q(M,M minus D(C)) = H_(2l-q)(A), and forgetting the relative condition becomes the inclusion of primal chains A -> K. The same dual-cell identification on all of K gives ordinary Poincare duality. This is a finite-complex implementation of the support square; it is conditional on a suitable PL triangulation and the incidence/duality and cellular-to-singular comparisons. It does not assert that an arbitrary topological triangulation has manifold dual blocks.

## Exact donor entry points

Donor revision c7d5c94b44882a3b58e598a0bd22741e3b11eb8c, `Other/AlgebraicGeometry/LefschetzOneOneReduction.lean`, has the following initial part of `exists_rationalSheafCycleClassOnCycles_eq_of_obligations`:

- `hclear alpha` produces m, beta, hm, hbeta, with the rational image of beta equal to m • alpha and m nonzero.
- `zsmul_mem_hodgeClasses` preserves the rational Hodge condition under multiplication by m.
- `exists_holomorphicUnitExtension_of_integral_hodgeClass` produces a holomorphic unit extension E with the specified Chern-class equality.
- The same file's `hasDivisorOfUnitExtension_of_algebraicModel` uses `hmodel E` to obtain L, hL, and an analytification isomorphism e before invoking hdivisor.

In the new route, stop at that algebraic model. The donor's final `lefschetzOneOne` supplies `hasIntegralDenominatorClearing X` and `hasAlgebraicModel_of_analyticLineBundlesAlgebraize X (analyticLineBundlesAlgebraize X)`. The exact comparison between the extension Chern class, the analytic line bundle, rational singular cohomology, and registered periods is still necessary. In particular the donor's sheaf class is not simply identified definitionally with the singular class used above. Prove restriction to the trivializing analytic open is zero in the actual cohomology model, then transport the supported duality square.

Source: https://github.com/Paul-Lez/HodgeConjecture/blob/c7d5c94b44882a3b58e598a0bd22741e3b11eb8c/Other/AlgebraicGeometry/LefschetzOneOneReduction.lean
Final theorem and its inputs: https://github.com/Paul-Lez/HodgeConjecture/blob/c7d5c94b44882a3b58e598a0bd22741e3b11eb8c/Other/AlgebraicGeometry/LefschetzOneOne.lean

The potentially avoided branch is the donor's cycle-class realization via `hasDivisorClassOfCartierData` and related local winding comparisons. Do not infer an import-closure or byte reduction before actually auditing dependencies. Remaining obligations include the algebraic/analytic smoothness and dimension comparison, registered period comparison, singular-support rational polarized lifting, support duality and exact registered chain transport. No native source or acceptance is added by this note; the existing source-bound hosted jobs remain unchanged.
