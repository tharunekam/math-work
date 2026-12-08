# Analytic-rank reduction of the remaining quadratic regime

This is a structural refinement of EXCEPTIONAL_DIRECTIONS.md, not the prize root. Let all notation be as in RESEARCH.md.

## 1. Gauge-invariant four-linear tensor

Define

    T_B(s,u,v,x)=B(x wedge v,s wedge u)+B(u wedge v,s wedge x),
    U_B(s,u,v,(x,y))=T_B(s,u,v,x)+T_B(s,v,u,y).

Here the fourth input of U_B lies in V direct-sum V, and both are genuinely four-linear over F2. The two summands in U_B are exactly the forms Lx,Ly. Averaging the additive character over the last input gives the exact identity

    bias(U_B) = E_{s,u,v,x,y} (-1)^U_B(s,u,v,(x,y))
              = E_s D_s = 2^(-arank(U_B)).

Include s=0 with D_0=1. The bias is positive and arank is between 0 and m. The tensor is invariant under adding a four-form to B, because both evaluations in each T_B then agree by alternating symmetry.

For a fixed delta>0 assume arank(U_B)>=delta*m. For any 0<lambda<delta Markov gives

    |{s != 0 : D_s > N^-lambda}| <= N^(1-delta+lambda).

Apply the exceptional-direction theorem with gamma=lambda/4 and exceptional deficit delta-lambda. On the full ambient space this forces BOTH monochromatic colors at affine-independent size c sqrt(m), for every c satisfying

    c^2 < min(lambda/8, 2(delta-lambda)/5).

Optimizing at lambda=16 delta/21 gives c^2<2 delta/21. All switches are unrestricted. In particular any avoiding sequence must have arank(U_B)=o(m).

The same algebra gives a growing-rank version: if a=arank(U_B)->infinity but a=o(m), choose eta=2^(-gamma a), bad-direction threshold eta^4, epsilon=2^(-alpha a). For gamma<1/4, f<=N*2^(-(1-4gamma)a), and the exceptional direction proof works with k=floor(c sqrt(a)), provided c^2<alpha<gamma/2 and c^2/2+2alpha<1-4gamma. The affine-span term is negligible since a<=m, while every other ratio decays exponentially in a. For example any c^2<2/21 is allowed by choosing constants near the optimized values gamma=4/21, alpha=2/21. This is an unconditional lower bound of order sqrt(arank(U_B)) for all B of growing analytic rank, not just random B.

## 2. Exact zero-tensor characterization

T_B=0 if and only if B factors through an alternating four-form on V. Write b(a,b,c,d)=B(a wedge b,c wedge d). It is four-linear and invariant under transpositions (1,2),(3,4), and pair exchange. The vanishing equation T_B=0 adds invariance under (1,4). The transpositions (1,2),(3,4),(1,4) generate all permutations, so b is symmetric under every permutation. If two arguments agree, move them into the first pair, whose wedge is zero. Thus b is alternating, and the universal property of the exterior power gives a linear four-form omega. The converse follows directly from alternating symmetry. Also U_B=0 iff T_B=0 (take y=0 in one direction). All statements hold on any restricted subspace.

If this occurs on a d-dimensional linear subspace H, let q(u,v)=Q(u wedge v)+Q(0) on H. For fixed v, additivity in u follows from

    q(u+u',v)=q(u,v)+q(u',v)+B(u wedge v,u' wedge v),

and the last term is omega(u,v,u',v)=0. Symmetry gives additivity in the other variable. Also q(u,u)=0. Thus q(u,v)=ell(u wedge v) for some linear ell on exterior^2 H. On H the triangle template is therefore

    Q((a+x) wedge (a+y)) =
       Q(0)+ell(a wedge x)+ell(a wedge y)+ell(x wedge y).

Absorb ell into the arbitrary switch g on H. Ordinary graph Ramsey forces a monochromatic triple set of at least floor(d/2)+1 vertices (one of the two colors): R(k,k)<=binom(2k-2,k-1)<=2^(2k-2), and |H|=2^d. This graph reduction requires no rank bound on g.

## 3. A low partition-rank obstruction

Let r be the partition rank of T_B as a four-linear form, where a rank-one term is a product of multilinear functions on two nonempty complementary sets of slots. Fix a decomposition of length r. Every term of type 1+3 has a linear factor on one V slot. Restrict all four slots to a common subspace H_0 annihilating those linear factors, of codimension at most the number r_1 of such terms. Every remaining term is type 2+2. Choose one bilinear factor from each, yielding b=r-r_1 bilinear forms on H_0 (not assumed symmetric or alternating). Seek a subspace H of H_0 on which each chosen bilinear form vanishes identically on H x H.

If n=dim H_0, this is possible with dim H>=floor(n/(2b+1)). Indeed, extend any such d-space by working in a linear complement. For every chosen form impose its left and right orthogonality to all d basis vectors of H, costing at most 2bd linear conditions on the (n-d)-dimensional complement. Impose additionally the b equations L_i(v,v)=0 of Boolean degree at most two. If n-(2b+1)d>2b, the sum of their polynomial degrees is less than the dimension of the linear solution space. The elementary F2 Chevalley-Warning parity argument says the number of common zeros is even: the product of (1+L_i(v,v)) is a Boolean polynomial of degree at most 2b, whose sum on a larger Boolean cube is zero mod 2 since every monomial omits a variable. As zero is a solution, a nonzero solution exists. This nonzero vector lies outside H and the new space remains totally isotropic for every L_i by bilinearity. Extension works for every d<floor(n/(2b+1)).

All partition terms of T_B then vanish on H^4, so Section 2 applies. In particular the maximum monochromatic cardinality under arbitrary g is at least

    floor( floor((m-r_1)/(2(r-r_1)+1))/2 )+1,

and hence is Omega(m/(r+1)) for r<=m/2. This proof works for any available partition-rank decomposition, not only a minimal one, and does not invoke a tensor-rank conjecture. If all terms are slices, the stronger bound Omega(m-r) holds. Thus an avoiding sequence must have partition rank of T_B growing faster than sqrt(m).

## 4. Relation to recent prior art and the actual remaining window

The November 23, 2026 preprint by Qiyuan Chen and Ke Ye, 'Partition rank and analytic rank over finite field', arXiv:2611.30721, claims the general linear comparison PR <= C_d AR over every finite field, resolving the longstanding partition-rank/analytic-rank conjecture. Source: https://arxiv.org/abs/2611.30721. Its abstract and first-page theorem claim were located during this run; the full proof has not been independently checked here, so we do not attribute its result to W163 or rely on it as a kernel-verified theorem.

If one invokes that claimed comparison for the four-linear U_B, then partition rank of T_B is at most PR(U_B) (restrict last slot to (x,0)) and hence O(arank(U_B)). Section 3 would exclude arank(U_B)=O(sqrt(m)) from any avoiding sequence, while Section 1 already unconditionally excludes arank(U_B)=Omega(m). A possible quadratic counterexample would therefore have to exploit the intermediate regime sqrt(m) << arank(U_B) << m; high-rank adaptive switching alone is not sufficient. The two bounds only give max(Omega(sqrt(a)),Omega(m/(a+1))) with a=AR(U_B), so the worst-case exponent is still 1/3, not 1/2. This is a genuinely unresolved interval, not a proof of the desired Ramsey exponent. The next mathematical goal is a stronger structural inverse theorem for this specific curvature-type tensor that treats low-rank 2+2 partitions more efficiently, or an independent construction outside the quadratic regime.

No external originality claim, and no new submission. The arank identity, deterministic high-rank obstruction, zero-tensor characterization, and low partition-rank restriction argument above are analytic; the comparison in Section 4 is explicitly separate published/preprint prior work.
