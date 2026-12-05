# Dense genuine collision families and the size of the exceptional set of scales

Put u=(3+√13)/2, λ=u², L_j=λ^j+λ^(−j), and let τ(n) be the first radius where two distinct integral ball vertices have the same image in the registered finite group. The same definition may be taken separately in the integral projective group and in the original signed SL₂ group. Fix any consistent convention at half integers for n_j(θ)=round(θL_j), θ>0.

* There is an explicit dense countable set of positive algebraic centers θ∈ℚ(√13) for which **every sufficiently large j** satisfies τ(n_j(θ))≤8j+C_θ, in both groups.
* For every prescribed H(j)→∞, H(j)=o(j), the set of θ for which τ(n_j(θ))≤8j+H(j) in both groups for infinitely many j contains a dense Gδ subset of (0,∞) and has Hausdorff dimension zero. In particular it contains uncountably many transcendental θ even if H grows more slowly than log log log j.
* The larger set on which liminf_j τ(n_j(θ))/j=8 likewise has Hausdorff dimension zero, although it contains a dense Gδ. Hence away from a set of Hausdorff dimension zero, every fixed positive center has some **positive linear improvement**: eventually τ(n_j(θ))≥(8+ε_θ)j. This last assertion holds for each of the two original metrics.

These are assertions about genuine collisions for the exact registered marking. Small trace alone would be insufficient to establish their existence.

## A dense set of exact quadratic centers

Let A=C_3, C=C_2 with C_a=[[a,1],[1,0]], and P,Q the spectral projectors of A for u and −u^(−1). For fixed k≥1 and m∈ℤ define

    θ_{m,k} = u^m tr(P C^k).

Both real eigenvectors of A may be chosen orthonormally, and its dominant one has positive coordinates. Thus tr(P C^k)>0 since C^k is nonnegative and nonzero with positive action on this vector. Also P has entries in ℚ(√13), so θ_{m,k} belongs to that field. For all sufficiently large j the positive continuant W_j=A^{2j+m}C^k has cost 8j+4m+3k and

    tr W_j = θ_{m,k} λ^j + (−u^(−1))^m tr(Q C^k) λ^(−j).

Its trace differs from θ_{m,k}L_j by O_{m,k}(λ^(−j)). It is an integer, so it is exactly the specified nearest integer for all sufficiently large j. Cayley–Hamilton gives W_j²≡−det(W_j)I mod tr W_j. The explicit doubled alternating shear spelling in b9b98d6e4b9074fbb7701bb6cef156dc4fcc4c1d has length twice the continuant cost. It is hyperbolic and contains a rotation, allowing either integral central sign by replacing S with S⁻¹. One sign is a nonidentity principal lift in the full signed group. Cutting the word at its midpoint yields the claimed actual signed and projective collisions. This constructive implication imposes no upper square-window condition.

To see density, the dominant eigenvalue of C is v=1+√2. Its positive eigenline is not perpendicular to that of A. Thus tr(P C^k)=a v^k+O(v^(−k)) with a>0, by the orthogonal spectral decomposition of C. The ratio log v/log u is irrational: an equality of nonzero positive integral powers would lie in the intersection of the distinct quadratic fields ℚ(√2) and ℚ(√13), hence would be rational, while no positive power of v>1 is rational since its conjugate has absolute value less than one. Therefore the fractional parts of log_u tr(P C^k) are dense, even after dropping any finite initial segment. Multiplication by any u^m provides density of the actual θ_{m,k} in all of (0,∞).

## Dense Gδ via the physical reduction moduli

For each integer J take the union, over j≥J and physical moduli n with both collisions by 8j+H(j), of the open intervals ((n−1/2)/L_j,(n+1/2)/L_j). This is open and dense: every open positive interval contains a θ_{m,k}, which is strictly inside one of those physical rounding intervals for each sufficiently large j, and eventually H(j) exceeds the fixed 4m+3k. The countable intersection of these open dense sets gives the stated residual subset. Every point of the intersection has the claimed infinitely many genuine collisions. The union for just one metric only increases this set.

## Hausdorff cost of a collision

Work on any compact positive annulus a≤θ≤b. A nonidentity collision yields a hyperbolic principal circular spelling of length at most 16j+2H and at least 16j−O_{a,b}(1), with trace ±kn²±2, 1≤k≤exp(C(H+1)). Here H≥0 is at most a small fixed multiple of j. Nonidentity elliptics and parabolics are excluded for large j. As in 06c13196c28a7ca756e63f8680d3df13bcc87d01, marking at most C(H+1) letters leaves substrings of the optimal eight-periodic word. Let h=H+1. To list all projective spellings, choose their lengths and marked positions, the marked letters, and one of finitely many phases on each complementary interval. For all sufficiently small h/j the number of possible spellings is bounded by

    exp(C h (1+log(1+j/h)) + C log(1+j)).

Indeed there are at most Cj possible total lengths and the sum of the relevant binomial coefficients times an absolute constant to the number of marked positions has the displayed bound. For each such spelling its trace is fixed. For each k and the bounded choices of signs there is at most one positive n solving the trace identity. Consequently the number of possible original physical moduli has the same displayed bound after changing C. Distinct integral signs require no further enumeration as a signed collision always gives a nontrivial projective one at these moduli.

Each n contributes a θ-interval of length 1/L_j=O(λ^(−j)), allowing closed endpoints for the upper bound. If H(j)=o(j) there are exp(o(j)) intervals. For every s>0 their s-dimensional costs sum over j to a convergent series, whose tails tend to zero. The infinitely-often set therefore has Hausdorff dimension zero. Countably many annuli cover all positive centers.

More generally the same estimate at H=εj bounds the limsup Hausdorff dimension by C ε(1+log(1+1/ε))/log λ. For all θ in the annulus, the genuine principal trace lower bound gives τ(n_j(θ))≥8j−O_{a,b}(1). Any θ with liminf τ(n_j(θ))/j=8 lies in each of the ε-limsup sets. Their dimension bound tends to zero. Combined with the explicit dense collision families, this gives the last conclusion. The effective algebraic result 5267fa45ca0bf2a787289e657e5cfe8541954aab and this category/measure distinction concern different subsets of actual modulus sequences.
