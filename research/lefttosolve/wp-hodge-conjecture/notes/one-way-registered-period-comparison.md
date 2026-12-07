# R2.H1: one-way registered period comparison without a new smooth-boundary theorem

Paper integration lemma, not a native verdict. This supplies the direction required by the registered hypothesis: a smooth rational cycle annihilating every registered OffDiagonalTest has ordinary homology class of type (-k,-k). It does not construct Hodge theory in Lean. It identifies an extension and evaluation route that does not require the worker's registered Stokes lemma or its smooth-to-ordinary homology isomorphism as separate inputs to this implication, if the donor's de Rham integration comparison is available.

## Exact geometric setup

Use the exact statement in canonical 997928d93fc1e23fe4f786e20b162f2d22330dcb, statements/wp-hodge-conjecture.lean, and reduction wp-hodge-conjecture.R2. Put m=2k>0. Let X be a SmoothProj projector locus, M its compact embedded complex manifold, and A the finite-dimensional real ambient matrix space HSpace n. The projective chart and smoothness comparison remain hypotheses of this paper lemma.

Suppose the existing global retraction construction (W863ProjectiveRetraction.exists_retraction) has been verified: there is a smooth map R:A -> A fixing X and taking an open neighborhood N of X into X. Then R restricted to N is a smooth map N -> M, since M is an embedded submanifold. Choose a smooth real cutoff chi with support contained in N, identically one on a neighborhood of the compact X. This is a standard finite-dimensional bump construction. For a smooth intrinsic complex-valued m-form beta on M, define the ambient form

    omega(x)(v_1,...,v_m) =
      chi(x) beta(R(x))(D R(x)v_1,...,D R(x)v_m)   if x in N,
      0                                           otherwise.

Here D R(x)v_i is read in the embedded tangent space at R(x). This is smooth of all orders on N; every point outside N has a neighborhood on which chi vanishes, so the zero extension is smooth there too. The inclusion i:M -> A satisfies i^*omega = beta because R i = id_M and chi i = 1. No extension of beta's coefficients individually is required. In a manifold implementation it suffices to pull back beta by the smooth map R|N and use a cutoff; the resulting m-form on the open subset of A can be viewed in the globally trivial tangent bundle of A.

## Verify the exact quantifier over all HolLiftInto

The registration tests *all* holomorphic homogeneous lifts g:U -> C^(n+1), not just the charts. For any such lift and u in U, let F=projPt composed with g. Near u choose a nonzero coordinate g_j; normalization g_i/g_j is holomorphic. Near F(u) use a registered immersion chart h:V -> C^(n+1), with the same coordinate h_j nonzero after shrinking. Write q_h=(h_i/h_j)_{i != j}. Its complex derivative is injective: a vector killed by Dq_h is killed by the real derivative of the chart projector, because the projector is the smooth function of normalized coordinates with jth entry one. Registered immersion then kills only the zero vector. Select d coordinate rows of Dq_h with invertible complex d-by-d minor. The projection of q_h to those d rows has a local holomorphic inverse by the complex inverse function theorem. The continuous registered chart inverse ensures F takes a sufficiently small neighborhood of u into that inverse branch. Applying the selected coordinate ratios of g and this holomorphic inverse gives a local holomorphic map f into V satisfying F=projPt composed with h composed with f. The equality of coordinate ratios follows from equality of nonzero projectors (the normalized coordinate ratio is P_ij/P_jj). In particular this establishes the complex-linear tangent factorization for F, including nonimmersive lifts.

If beta is closed of pure type (a,b), a+b=m and a != b, then naturality of exterior differentiation gives F^*d omega = d(F^*omega)=d(f^*beta)=0. Evaluated at arbitrary (m+1) chart vectors this is exactly the first tangent clause in OffDiagonalTest. Complex linearity of Df and the pure type of beta give

    omega(F(u))(D F(u)(z v_i))_i
       = z^a (conj z)^b omega(F(u))(D F(u)(v_i))_i

for every unit complex z, exactly the second clause. Thus the same ambient omega satisfies the registered test, with the same fixed a,b for every lift and every point. The argument needs no ambient complex structure compatibility: the projector embedding is only real smooth, and the complex structure is used before its derivative.

## Evaluate the exact registered simplex integral

For any registered smooth supported simplex s, let G be the actual classical choice made by simplexExtension s. On the interior of the affine standard simplex G lands in X, so there it is a smooth map to M and its differential takes values in the tangent space. On that open set the integrand of simplexPeriod omega s is the coefficient of G^*beta on the ordered coordinate vectors (since i^*omega=beta). The boundary has Lebesgue measure zero for m>0, so the two integrals agree. The orientation is the ordered affine coordinates omitting barycentric vertex zero, i.e. the ordinary oriented singular simplex; no extra sign or factorial is introduced. Finite rational linearity gives

    period omega c = integral_c beta = <[beta], [c]>.

The last equality uses the de Rham comparison evaluated on a smooth singular cycle, not invariance of the registered fallback on arbitrary continuous chains. In particular this proof does not apply Stokes to an arbitrary continuous bounding chain. It only uses the smooth input c of H1/H3. Degree zero is separate and there are no off-diagonal types in total degree zero.

## Detect the Hodge type

For compact Kahler M, Hodge decomposition of complex degree-m cohomology has a basis of harmonic representatives of pure bidegree, all closed. Choose a basis separately in each summand H^(a,b), a != b, and apply the extension above to each basis form. The registered vanishing hypothesis annihilates their evaluations, hence annihilates the full off-diagonal direct sum. Under the dual Hodge decomposition on H_m(M;C), the annihilator of that direct sum is the component of type (-k,-k). Since c has rational coefficients, [c] is the required rational Hodge class. This direction needs only existence of the relevant harmonic representatives, the integration pairing on smooth singular cycles, and the indicated geometric comparisons. There is no need to identify every registered ambient test with a cohomology class for the H1 proof.

## Implementation status and scope

This narrows the period-comparison interface to: (1) the embedded complex manifold and normalized-coordinate factorization, (2) the global retraction and cutoff for extending closed pure-type forms, (3) the donor de Rham comparison evaluated on the exact smooth simplex with its affine orientation, and (4) Hodge decomposition and harmonic representatives. These are still nontrivial formal requirements. In particular the donor comparison has not been checked to provide (3), and the worker's retraction/complex atlas have no full native verdict. No theorem in the accepted inventory is added. No claim is made that this reduces the actual dependency closure or fits the stock file limit; those need measurement. The source-bound H2 and H1 hosted workflow inputs are deliberately unchanged. The singular-support weight and polarized lifting steps and supported Chern duality remain separate; H3 remains open.
