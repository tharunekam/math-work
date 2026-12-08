# R2.H1: explicit jet incidence replaces parameter Sard

Paper-level integration lemma, native pending. This refines smooth-divisor-difference-support.md: eventual *very ampleness* replaces eventual global generation, so smooth divisors can be chosen by the same elementary lower-dimensional image-null principle used in the registered hyperplane incidence argument. No claim that very ampleness, analytic scheme comparison or the remaining H1 inputs are formalized.

Let M be a second-countable smooth complex projective manifold of dimension d=k+1, and B a very ample algebraic line bundle. Choose N global algebraic sections s_1,...,s_N inducing a closed immersion M -> P^{N-1}; assume the corresponding analytic map is an immersion. Write s_a=sum a_i s_i, a in C^N. We show that some s_a has empty or smooth complex hypersurface zero locus, without Sard or generic smoothness.

## 1. First-jet rank from the embedding

Near x choose a section s_j nonzero there and holomorphic coordinates z in an open U in C^d. Set f_i=s_i/s_j (so f_j=1). The map (f_i)_{i != j} in this affine projective chart has injective differential, hence its d-by-(N-1) derivative matrix has rank d. In the local frame s_j the first jet of s_a at z is the linear map

    J(z) a = (sum_i a_i f_i(z), (sum_i a_i partial_l f_i(z))_{1<=l<=d}).

The j-th column is (1,0,...,0); the other columns span all derivative coordinates. Thus J(z) has rank d+1. Equivalently, after choosing d independent derivative columns, the corresponding (d+1)-column minor with j has nonzero determinant. The condition J(z)a=0 is precisely the condition that s_a has a nonsmooth zero in the transversality sense at z; at a zero the derivative is independent of the chosen local frame up to a nonzero scalar. We require the stronger transverse-zero conclusion rather than merely smoothness of the reduced zero set.

## 2. Parameterize every bad coefficient vector

For any subset I of d+1 columns, let U_I be the open locus on which det J_I(z) is nonzero. These finitely many U_I cover U. Write K for the complementary columns. Every coefficient vector in ker J(z) on U_I is uniquely of the form

    a_K = b,   a_I = -J_I(z)^{-1} J_K(z) b,

where b ranges over C^{N-d-1}. Matrix inversion on the open invertibility locus is holomorphic (adjugate/determinant); the coefficients f_i and their derivatives are holomorphic. Consequently the bad coefficients from U_I lie in the image of a holomorphic map

    U_I x C^{N-d-1} -> C^N,

whose source complex dimension is d+(N-d-1)=N-1. This includes N=d+1, where the free coefficient space is zero-dimensional and the bad vector is zero.

A C^1 map from an open subset of R^m into R^n with m<n has Lebesgue-null image: cover the domain by countably many closed cubes with rational centers and rational positive side lengths contained in the domain. On each cube the derivative is bounded, so the map is Lipschitz by the segment mean-value estimate. Divide a cube into q^m equal subcubes; each image lies in an n-dimensional cube of side at most C/q, with C independent of q. The total covering volume is at most C^n q^{m-n}, tending to zero. For m=0 the image is a singleton. Countable subadditivity finishes. Thus each of the displayed jet-kernel parameter images is Haar-null in C^N. This is the elementary image-null principle underlying the canonical incidence construction; the exact Lean lemma and real/complex coordinate transport still need a source-level adapter.

Choose a countable analytic coordinate atlas with a nonvanishing frame s_j on each patch (second countability and finitely many possible j suffice). The union of all bad images over atlas and minors is null. Its complement is nonempty since a real cube in C^N has positive measure. Choose a outside it. At any zero the derivative of the local section coefficient is nonzero; the complex implicit function theorem gives a smooth hypersurface of dimension d-1. Empty zero loci are allowed. The zero set is algebraic and closed, and its complement trivializes B. For d=0 the same rank argument is just value evaluation and the selected section is nowhere zero. No regular-value theorem for a projection is needed.

## 3. Return to the divisor difference

For an arbitrary algebraic line bundle L on M choose an ample A and m large enough that both L tensor A^m and A^m are very ample (the standard eventual very-ampleness theorem). Apply the preceding argument separately to these bundles. Chern additivity and triviality on each complement, followed by the existing smooth-neighborhood singular-cap support lemma, give two carried classes of degree 2k whose difference represents c1(L) cap [M]. Their proper images lie in a finite algebraic union covered by countably many differentiable charts of dimension <= k, as in smooth-divisor-difference-support.md. No simultaneous transversality of the two divisors is required.

The change is a tradeoff: stronger algebraic input (very ampleness and analytic immersion comparison), but an explicit rank/minor and measure argument instead of Sard. It may reuse the registered incidence machinery and the existing chart differentiability work. No measured dependency savings and no native theorem acceptance. Still required: actual eventual very ampleness, algebraic/analytic comparison, jet-rank and image-null adapters, complex IFT, Chern additivity and restriction, cap/subdivision and ordinary PD, original singular-support polarized lifting, period comparison, proper image algebraicity, and registered chain transport. This does not solve R2.H1 or alter any active checker inputs.
