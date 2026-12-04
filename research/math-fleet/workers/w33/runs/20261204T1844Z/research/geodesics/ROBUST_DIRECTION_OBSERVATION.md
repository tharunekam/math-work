# A missing direction must be visible to smooth tests in any global maximum

Let H maximize the number of edges among square-free subgraphs of Q_n, n≥3. Write ρ=ρ_n, β=2ρ−1≥0 and d=n−1. Fix any direction i. In its transverse Q_d let S be the sites of retained i-edges and C its complement. The results below are ordinary counting and Fourier arguments, not a Lean checker receipt.

## An arbitrary test region, including its missing sites

For U⊂Q_d write u=|U|, h=|∂U|, M=U∩C, z=|M|, and L for the number of internal ambient edges of U with at least one endpoint in M. Then

    (βn−1)u ≤ 3h + 2(L−z) ≤ 3h + 2(d−1)z.                          (1)

The previously proved global checkerboard splice gives ρ e_Q(W) ≤ e_H(W)+(1−ρ/2)c_H(W) for every vertex set W (one inside extremal copy, original outside, crossings common on one checkerboard). For W=U×Q_1 the ambient internal edge count is 2e_Q(U)+u and c_H(W)≤2h. At most e_Q(U)+L horizontal edges are retained: a horizontal site edge may appear in both layers only if an endpoint lacks its vertical. There are exactly u−z verticals. Substitute these bounds and 2e_Q(U)=du−h. The coefficient on h after rearranging is β + 4−2ρ = 3. The second inequality follows from L≤dz. For U⊂S this recovers the earlier expansion bound. It also bounds the missing fraction of *any* nearly invariant region, even a very rare one.

For any nonnegative f on Q_d, integrate (1) on the sets {f>t}. With unnormalized sums and TV(f)=Σ_{xy∈E(Q_d)} |f(x)−f(y)| this gives

    2(n−2) Σ_C f ≥ (βn−1)Σ f − 3 TV(f).                           (2)

Thus even weighting the root after inspecting H cannot hide its missing edges if the weights have sublinear normalized variation and the limiting density exceeds 1/2. No independence of H or the weights is required.

## Low-degree polynomial tests

Take f=g² for a real function g. Write E(g)=Σ_edges(g(x)−g(y))². Cauchy gives TV(g²)≤[2d E(g) Σg²]^(1/2). If g has Walsh degree at most r then E(g)≤2r Σg²: the cube Laplacian acts on character A by 2|A|. Consequently

    2(n−2) Σ_C g² ≥ [βn−1−6√(dr)] Σg².                            (3)

The Rayleigh-quotient version follows by keeping E(g). Under a fixed limiting surplus β>0, every nonzero polynomial of degree o(n), in every transverse direction, places at least β/2−o(1) of its squared mass on missing sites. This conclusion concerns all polynomials at once, not only indicator functions of wide subcubes. It is also a lower bound on the smallest eigenvalue of the multiplication-by-1_C operator compressed to the low-degree space. It does not bound β without a separate reason that some polynomial has lower missing mass.

## Coordinate subcubes, product weights, and the double-edge correction

Use a transverse coordinate subcube of codimension k, so its full cylinder T has dimension m=n−k. Let η be its fraction of missing verticals, M their sites and e_Q(M) their induced transverse edges. For m≥2,

    e_H(T) ≤ (m+1)2^(m−2)+(m−2)|M|−e_Q(M).

Indeed exactly (m−1)|M|−e_Q(M) horizontal sites can be doubled: this counts eligible sites, not actual doubles. Add the once-per-site ambient bound and all retained verticals. The pointwise subcube replacement inequality proved in POINTWISE_SUBCUBE_REPLACEMENT.md bounds the extremal deficit by c_H(T)/2. If p_j is the neighboring parallel subcube's openness in direction i across fixed bit j, at least 2^(m−1)(p_j−η)_+ vertical pairs are open in both subcubes. Each forces at least one of its two possible crossing-j edges missing. For different site pairs these edges do not coincide. Hence

    (2ρ_m−1)m ≤ 2k+1+2(m−2)η − 2 e_Q(M)/2^(m−1) − Σ_j(p_j−η)_+.    (4)

For η=0 this is the original certificate with its neighboring correction. For general η, since ρ_m≥ρ_n and last two terms are nonpositive,

    2(n−2)η ≥ βn−(2+β)k−1.                                        (5)

The estimate remains trivial for m=1 since the right side is nonpositive. In particular a sequence of almost-open subcubes of codimension o(n) in actual global maximizers along an unbounded subsequence would prove the desired limiting half bound. No such sequence has been produced.

Each independent transverse product distribution, with bit probabilities q_j, is a mixture of uniform coordinate-subcube laws: independently fix bit j to its favored value with probability |2q_j−1| and otherwise leave it free. Let K be the number fixed, so E K=Σ_j |2q_j−1|. Applying (5) on each subcube gives

    2(n−2) P_product(i missing) ≥ βn−1−(2+β)Σ_j |2q_j−1|.           (6)

Thus any product observation with sublinear total bias, or any mixture with such a bound in expectation, still leaves missing probability at least β/2−o(1). Product entropy deficit o(n) suffices: for each binary marginal its relative entropy to the fair bit is at least (2q_j−1)²/2 in natural logs, then apply Cauchy. Relative entropy alone need not control variation for a general joint law (e.g. uniform on an even parity class); no such extension is inferred.

## Fourier concentration consequence

When 0≤r≤d/2, the exact identity Σ_edges(g(x)+g(y))² = 2dΣg²−E(g) replaces 6√(dr) in (3) by 6√(r(d−r)): the product E(2dΣg²−E) increases up to E=dΣg². Define c=max(0,[βn−1−6√(r(d−r))]/[2(n−2)]). The estimate Σ_C g²≥c Σg² also holds whenever the Walsh frequencies of g lie in *any* Hamming ball of radius r in the Boolean frequency cube. Multiplying by the character of the center translates that ball to the origin and preserves squared pointwise values.

Dually, if F is supported on S, the fraction of its Fourier energy in any such ball is at most 1−c. In fact for the orthogonal projection P onto that ball take g=PF. Since F vanishes on C, ||g||²=<F,g> ≤ ||F||·||1_S g|| ≤ √(1−c)||F||·||g||. Parseval gives the frequency statement, including the case g=0. This applies to the direction indicator 1_S and to an arbitrary signed or weighted signal carried only by its open sites. It excludes concentration of nearly all energy in a single low-radius ball at fixed excess; it need not exclude diffuse energy across many balls. No approximation or concentration theorem forcing such localization in a maximizer has been shown.
