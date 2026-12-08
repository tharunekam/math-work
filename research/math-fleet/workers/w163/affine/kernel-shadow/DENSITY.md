# Pair-incidence dimension and the dense affine-rank regime

Companion to RESEARCH.md. This uses the exact dependency-code rank theorem and the new kernel-shadow inequality to reduce dense compatible restrictions to a sharp threshold in their ambient affine dimension. All claims concern compatibility in the random quadratic Plücker model, not monochromaticity after arbitrary switches.

Let X contain 0,e_1,...,e_r in F2^r, and h=dim span{p(x):x in X}, where p(x) is the pair-incidence vector. Set M=C(r,2), N=|X|.

## Boolean monomial downset

Order all squarefree monomials by total degree and then by the sum of distinct vertex weights 2^i. Greedily select a monomial when its evaluation vector on X is outside the span of earlier evaluation vectors. Let D be the selected family of subsets. It has |D|=N, because the full Boolean monomials span all functions on X (expand point-indicator products). It is a downset. In fact, if the evaluation of monomial S is dependent on earlier monomials, multiply that evaluation relation by any variable j not in S. A term T preceding S yields a monomial T union {j} preceding S union {j}: this follows by degree if T has lower degree or contains j, and by the additive weight order otherwise. Hence every one-vertex extension of an unselected monomial is unselected. Iteration proves downward closure.

The empty set and all singletons are selected, since their evaluations on the affine basis are independent. The degree-at-most-two evaluation matrix has rank 1+r+h: the affine-basis rows give rank r+1 in the linear and constant columns and vanish in pair columns, and eliminating the linear columns of every remaining row leaves exactly p(x). Thus D contains exactly h pairs. Let G be the graph of those pairs and A its complement, with M-h edges. Every member of D is a clique of G, equivalently an independent set of A.

Write nu for the maximum matching size of A. A uniformly random subset of the r vertices avoids containing both endpoints of every matching edge with probability (3/4)^nu, by independence on disjoint pairs. Therefore

    N <= 2^r (3/4)^nu,
    M-h <= 2(r-1)*nu
         <= 2(r-1) log_{4/3}(2^r/N).

The second inequality holds because the endpoints of a maximum matching cover every edge (otherwise that matching could be enlarged). In particular, if log_2 N = r-o(r), then h=M-o(r^2). This includes all fixed-positive-density restrictions as well as subexponentially sparse ones relative to their affine span.

A complementary bound on absolute cardinality comes from graph degeneracy. If G has degeneracy g, there is an induced subgraph of minimum degree g, hence at least g+1 vertices and at least g(g+1)/2 edges. Conversely a degeneracy ordering, obtained by repeatedly deleting a vertex of minimum degree, has at most g later neighbors per vertex. Every nonempty clique is specified by its first vertex and a subset of its later neighbors. Therefore

    N <= 1+r*2^g,     g(g+1)/2 <= h.

These two inequalities apply to all X with an affine basis; no genericity or random assumption is needed.

## Uniform exclusion of large incidence witnesses

In the random quadratic template on F2^m, a compatible X of affine dimension r and incidence dimension h supplies an ordered affine basis and h extra points whose p(x) are linearly independent. These witness points have the same compatibility rank as X by the exact formula in dependency-code/RESEARCH.md. Their number is at most 2^{m(r+1)+rh}. Their compatibility probability is 2^{-R}.

Write d=hM-h(h+1)/2. The shadow theorem yields R>=C(r,3)+(1/3-o(1))*d uniformly as r tends to infinity. Since d>=h(M-1)/2, this gives R>=(1/12-o(1))*h*r^2. Consequently, for every fixed epsilon>0, with probability tending to one as m tends to infinity, no compatible X has

    h*r >= (12+epsilon)*m.

Indeed the displayed condition implies r tends to infinity (h<=r(r-1)/2). The witness counting exponent m(r+1)+rh, subtracted from R, is at least c_epsilon*m*r for all sufficiently large m: absorb rh into the rank coefficient at cost 1/r, and use r->infinity to absorb the extra m. Union bound over at most (m+1)^3 possible pairs (r,h). No assumptions on the number of dependent extra points are needed.

In the regime r=o(sqrt(m)) the threshold improves to (6+epsilon)*m: the assumed h*r >= (6+epsilon)*m forces h/r -> infinity, and the stronger bound I<=d/3+C(r,3) gives

    R=C(r,3)+d-I >= (2/3)*d >= (1/6-o(1))*h*r^2.

The same witness count and slack argument applies. More explicitly, R>=(2/3)*d holds for every r,h, because the pure-four-set loss is at most d/3 and the triangle projection loss is at most C(r,3). Thus the (6+epsilon)*m exclusion actually holds uniformly for all r, without using r=o(sqrt(m)). The weaker (12+epsilon) estimate is included only to indicate how the uniform shadow theorem would enter without the direct pure-four-set estimate. The stronger uniform conclusion supersedes it.

For restrictions with h=M-o(r^2), d=(1+o(1))*r^4/8, so R>=(1-o(1))*r^4/12, asymptotically the full-space rank 3*C(r,3)+2*C(r,4). It follows that, uniformly, compatible restrictions whose size is 2^{r-o(r)} have r^3 <= (12+o(1))*m with high probability (in the sense that for any fixed positive threshold slack and sufficiently small relative log-density deficit the probability of a counterexample tends to zero). This is a sharp leading-scale upper estimate for the dense-affine regime relative to the full rank threshold, not a proof of a matching lower threshold for every possible density.

## Next mathematical step

The remaining compatibility problem is sparse restrictions with affine dimension below the simplex threshold and with comparatively small pair-incidence dimension. The downset bound ties their absolute cardinality to h, but does not prevent very large sparse restrictions. More fundamentally, compatibility is only a necessary condition for monochromaticity under adaptive pair switches; solving this separate switching problem remains indispensable.

The proof of the monomial downset is elementary; the underlying standard-monomial/degeneracy techniques are known. The executable audit verifies exact evaluation ranks, downward closure, exact graph matching numbers, and cardinality inequalities on every subset containing the standard affine basis through dimension 4 and deterministic larger cases. External novelty unconfirmed; no root or upstream credit claim.
