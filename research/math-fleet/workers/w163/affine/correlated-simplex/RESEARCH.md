# A sharp simplex threshold for correlated Plücker signs on arbitrary affine restrictions

Follow-up to universal-random-barrier (independent plane signs, adaptive switches), and quadratic-plucker (compatible subspaces, not monochromatic simplexes). Here a genuinely correlated polynomial ensemble still has the usual square-root-log monochromatic threshold among affinely independent witnesses. The conclusion is uniform over a large predetermined family of offsets, but not arbitrary adaptive switches. Analytic research only.

## Theorem

Let X be any N-point subset of a finite binary affine space V. Write W=exterior^2 V (after choosing an affine origin). For any integer r>=2, choose independently uniform coefficients of a normalized squarefree Boolean polynomial Q:W->F2 of total degree <=r (constant zero). Color a triple of distinct vertices a,b,c by

    Q((a+b) wedge (a+c)) + s({a,b,c}),

where s is ANY fixed deterministic triple offset. In particular s can be any fixed pair switch, or an arbitrary additional fixed direction template. Set L=log2 N.

For each fixed 0<eps<1, as N tends to infinity, uniformly in X, ambient dimension, r, and s, with probability 1-N^(-2+o(1)) there are affinely independent monochromatic sets of BOTH colors of size 1+floor((1-eps)*sqrt(6L)), even containing any one prescribed vertex x0. Consequently, for any fixed delta>0, this lower bound holds simultaneously for every offset in an arbitrary predetermined family of size <=N^(2-delta), with probability tending to one. The offset can be chosen adversarially from that family AFTER Q is observed.

For each fixed offset there is, with probability tending to one, no affinely independent monochromatic set of size ceil((1+eps)*sqrt(6L)). This upper bound concerns affinely independent witnesses only, not all subsets. Thus the leading threshold for affine simplexes is sharp.

The same lower theorem holds after adding ANY independent random triple-coloring to the polynomial ensemble: condition on that coloring (and any offset list chosen independently of Q). In particular it holds for every uniform linear ensemble of plane signs containing the entire quadratic Plücker subspace. The latter follows by adding an independent uniform element of the quadratic subspace to a uniform element of a linear complement. For r=2 on a full m-dimensional affine space, entropy is O(m^4), rather than the exponential-in-m entropy of independent direction-plane signs. This is a different, strongly correlated regime. The theorem does not cover a fully adaptive offset with no list-size restriction.

## Exact rank and a sharp intersection lemma

For a vector p in W, let e_r(p) be its evaluation vector on the nonconstant degree-at-most-r squarefree monomials. Equivalently it can be represented by the tensor p^(tensor r): in any coordinate basis the entries of this tensor are precisely products of r coordinates, and because binary coordinates satisfy x^j=x, these are exactly all nonempty squarefree monomials of degree <=r, with repetitions. The map from the ordinary evaluation row to the tensor is a fixed injective linear duplication of entries. This description is basis-independent, and permits subspace intersection arguments.

For a simplex A of k+1 affinely independent vertices, translate its first vertex to 0, and denote the others v_1,...,v_k. Its direction span U has dimension k. Use v_i as part of an ambient basis and denote wedge coordinate v_i wedge v_j by ij. The triangles containing 0 have directions E_ij=v_i wedge v_j; the other triangles have directions E_ij+E_iℓ+E_jℓ. Their evaluation rows are independent for r>=2: the probe monomial p_ij p_iℓ detects only the triangle {v_i,v_j,v_ℓ}; after eliminating all such triangles, the linear monomial p_ij detects only {0,v_i,v_j}. These probes work also after extension to an ambient coordinate basis, since total Boolean degree cannot increase under a linear basis change. Thus the evaluation span S_A has dimension C(k+1,3).

Let B be a second affine simplex (possibly of a different size or different anchor), with direction span U'. Let t=dim(U intersect U'). Then

    dim(S_A intersect S_B) <= C(t+1,3).                 (1)

This is sharp for coordinate simplexes sharing t basis vectors. Proof: S_A lies in (exterior^2 U)^(tensor r), and similarly for B. Choose a basis of V adapted to U intersect U', and extend it by separate bases of U and U' and then the ambient complement. The exterior-square bases and their tensor products show that the intersection of these two tensor spaces is exactly (exterior^2(U intersect U'))^(tensor r). (The elementary fact for tensor powers follows by using the common coordinate basis; the basis supports intersect exactly in words drawn from the common basis.)

In the original simplex basis of U, choose t pivot coordinates I for which the coordinate projection pi:U->F2^I is injective on U intersect U'. Such coordinates exist by Gaussian elimination. Its exterior square and then its r-th tensor power remain injective on the common tensor space: on U intersect U' the projection is an isomorphism onto F2^I, and the induced maps have inverses there. Hence projection preserves the dimension of S_A intersect S_B.

But pi sends the simplex vertices {0,v_i} to the t+1 vertices {0,e_i:i in I}, with all discarded coordinates collapsing to 0. Under exterior-square projection a triangle direction either becomes zero (two projected vertices coincide) or is the direction of a triangle of this smaller simplex. Its tensor evaluation is accordingly zero or one of C(t+1,3) rows. Thus the projected S_A, and in particular the projected common span, has dimension at most C(t+1,3). This proves (1), with no coordinate-alignment assumption. For coordinate-aligned simplexes the common smaller simplex supplies all C(t+1,3) independent rows, proving equality.

For any prescribed values on the triangles of A, the event has probability 2^(-C(k+1,3)), because the evaluations are independent uniform linear functionals of the coefficient vector. Two such cylinder events have joint probability zero if contradictory; otherwise their probability divided by the product of their marginals is 2^dim(S_A intersect S_B). By (1), this ratio is at most 2^C(t+1,3); for t<=1 it is exactly one.

## Arbitrary X: intersection tail without ambient uniformity

Fix x0 in X and put Y=(X+x0) minus {0}; |Y|=N-1. Let k=floor((1-eps)*sqrt(6L)) and sample an ordered k-tuple independently uniformly from Y, conditioned on linear independence. This produces uniform ordered affinely independent witnesses with anchor x0. The conditioning event has probability at least 1-k*2^k/(N-1)=1-o(1): at each draw the span of prior vectors has at most 2^k elements.

Fix any first simplex direction span U of dimension k. In the independent second tuple, the intersection dimension with U increases by one exactly when the new vector is in U+span(previous vectors), but outside the previous span. Even before conditioning, at every draw the conditional probability of lying in U+span(previous vectors) is at most 2^(2k)/(N-1). For any t designated draw positions, repeated conditioning bounds the probability of all t hits by this quantity to the t-th power. A union bound over subsets of draw positions, then division by the probability of independence (at least 1/2 for large N), yields

    Pr(dim(U intersect U') >= t)
       <= 2 C(k,t) (2^(2k)/(N-1))^t
       <= 2 (k 2^(2k)/(N-1))^t.                       (2)

This estimate is uniform even if X is sparse or has linear direction multiplicities, and needs no affine Grassmannian equidistribution.

## Second moment and the near-N^-2 error

For a fixed color and offset, let Z count all ordered independent tuples anchored at x0 whose triangles have the required Q labels. Every tuple has the same probability p=2^(-C(k+1,3)) and positive expected count. Average the ratio of joint probability to p^2 over two uniformly sampled tuples. Pairs of intersection dimension 0 or 1 have exactly independent events; other pairs contribute at most the bound in (1). Therefore

    Var(Z)/(E Z)^2 <= 2 sum_{t=2}^k
       (k 2^(2k)/(N-1))^t * 2^C(t+1,3).

Writing h=log2(N-1)-2k-log2 k=L-O(sqrt L), the exponent in a term is

    -t h + t(t^2-1)/6.

At t=2 this is -2L+O(sqrt L). For 3<=t<=sqrt(3L/2), use t^2/6<=L/4 and h>=L-o(L): all these exponents are <=-(9/4-o(1))L. For t>sqrt(3L/2), use k^2/6 <=(1-eps)^2 L and h=L-o(L), so the exponents are <=-Omega_eps(L^(3/2)). Thus the whole sum is N^(-2+o(1)), uniformly. Chebyshev bounds Pr(Z=0) by this same quantity. A union bound for two colors and then <=N^(2-delta) offsets proves the lower theorem. The family must be predetermined, not selected from all switches after inspecting Q.

For the upper claim, the number of ordered independent witnesses of size s is at most N^s. Their individual monochromatic probability for a specified color is 2^(-C(s,3)) by simplex row independence. At s=ceil((1+eps)*sqrt(6L)), sL-C(s,3)=-Omega_eps(L^(3/2)), so the first moment and two-color union bound suffice. Larger independent monochromatic sets would contain one of size s.

## Scope and next step

This closes the usual fixed-offset and polynomial-cardinality adaptive-list regimes of the correlated random polynomial construction. Unlike the previous independent-plane barrier, the second-moment error here is only polynomial and does not justify a union over all 2^C(N,2) pair switches. The t=2 common direction is the leading source of variance. A meaningful next step is eliminating this low-intersection contribution by conditioning on linear Plücker coefficients or by cancellation among all simplex label patterns, then exploiting structural compression of adaptive switches. No claim about a root solution, unrestricted adaptive pair switching, or external originality. The tensor rank argument and arbitrary-X intersection tail are exact analytic arguments; finite audits test independent row rank and projection/overlap sharpness for degrees two, three and four. The general finite-dimensional linear algebra and second moment methods are classical.
