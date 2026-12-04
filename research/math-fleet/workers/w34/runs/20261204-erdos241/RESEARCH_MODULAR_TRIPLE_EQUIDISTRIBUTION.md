# Triple sums modulo growing integers under signed-core saturation

Worker w34, Erdos 241. This written implication uses the sixth-moment exhaustion and its discrete coefficient consequence. Suppose integer B3 sets A_j in [1,N_j] have m_j=|A_j|, N_j tending to infinity, m_j^3/N_j tending to lambda in (0,infinity), and A_j+A_j-A_j misses o(N_j) integers of [1,N_j]. Pass to a spatial weak limit mu of m_j^(-1) sum_{a in A_j} delta_{a/N_j}. Write e(x)=exp(2 pi i x).

## Relative mean-square equidistribution

Let q=q_j be any sequence of positive integers with q/N_j tending to zero. Fix three independent continuous label weights f_i on [0,1] and three signs eps_i. For r modulo q define

    p_j(r) = m_j^(-3) sum_{a,b,c in A_j} f_1(a/N_j) f_2(b/N_j) f_3(c/N_j)
                 1_{eps_1 a+eps_2 b+eps_3 c = r (mod q)}.

If v=product_i integral f_i dmu, then

    q sum_{r mod q} |p_j(r)-v/q|^2 -> 0.                              (1)

In particular, the numbers of ordered triple sums per class have root-mean-square relative error tending to zero. With all f_i=1, all but o(q) residue classes have (1+o(1))m_j^3/q representations, in the usual sense that some relative tolerance tending to zero can be chosen by a diagonal argument. For fixed q each residue has this asymptotic. The same statement applies to counts of proper triples with pairwise distinct entries for all unit weights: the total contribution of repeated triples is O(1/m_j) in probability mass, hence negligible outside o(q) classes by Markov. This last observation asserts convergence in probability over classes for the proper counts.

To prove (1), expand the squared norm. Let D_j(t) be the six-label correlation count equating the difference of two such weighted signed triples to the integer t, with complex conjugation on the last three weights. Full principal exhaustion gives a bounded continuous density h on [-6,6], of mass |v|^2, and for each eta>0 a constant K_eta such that

    |D_j(t)/m_j^3-lambda h(t/N_j)| <= eta

outside at most K_eta integers, for all sufficiently large j. This is the bounded-exception conclusion of RESEARCH_DISCRETE_SIXTH_EXHAUSTION.md. On the exceptional integers both terms are O_f(1): Cauchy-Schwarz for translated signed representation counts bounds the first by its zero-shift absolute-weight count. Equivalently Holder on the circle bounds the integral of the six normalized Fourier factors by the product of their uniformly bounded sixth norms, via B3 permutation counting. These estimates apply to every choice of the signs.

By expansion,

    q sum_r |p_j(r)|^2 = (q/m_j^3) sum_{t multiple of q} D_j(t)/m_j^3.

There are O(1+N_j/q) relevant multiples. Their total error is O_f(eta)+O_f(K_eta q/m_j^3) after weighting. The second term tends to zero, including the contribution of t=0. The remaining sum is a Riemann sum with mesh q/N_j and factor lambda N_j/m_j^3 tending to one. It tends to the integral of h, hence to |v|^2, on letting eta decrease to zero. Since the total mass of p_j tends to v, subtracting the constant v/q proves (1).

For the unweighted positive law p of one label modulo q, discrete Parseval rewrites (1) as

    sum_{k=1}^{q-1} |sum_r p(r)e(kr/q)|^6 -> 0.                       (2)

Thus the assumption gives control of the sum over every sublinear-denominator character grid, including grids with q far larger than m_j. At fixed q it also forces the labels themselves to be jointly equidistributed in space and residue: take the same continuous real weight for all three labels and all positive signs. The nontrivial character coefficients of the one-label weighted measure tend to zero by the cubed transform in (1), and inversion gives limit (integral f dmu)/q in every residue. Real and imaginary parts extend this conclusion to complex test functions. For growing q, (1) concerns three-fold convolutions.

## Other individual frequencies

For any fixed continuous weight f and real phases theta_j, put

    P_j(theta) = m_j^(-1) sum_{a in A_j} f(a/N_j) e(a theta).

Then N_j ||theta_j|| tending to infinity implies P_j(theta_j) tends to zero. Here || || is distance to the nearest integer. Indeed |P'_j| <= 2 pi N_j ||f||_infinity. A peak of height delta>0 supplies an interval of length c_f delta/N_j on which |P_j| >= delta/2. The integral there of |sqrt(m_j) P_j|^6 is bounded below by a positive constant depending on delta,f,lambda. The interval lies outside every fixed central arc of radius R/N_j for large j, and the normalized field exceeds every fixed truncation level there. This contradicts the off-central sixth-power uniform integrability from principal exhaustion, by first choosing the tolerance smaller than that lower bound and then fixing R and the truncation. The argument gives

    lim_{R->infinity} limsup_j sup_{||theta||>R/N_j} |P_j(theta)| = 0.

Repeatedly applying the assertion to fixed integer character combinations shows that for any fixed dimension d, the empirical points (a/N_j, a theta_{1,j}, ..., a theta_{d,j}) in [0,1] times the d-torus converge to mu times Haar probability whenever N_j ||sum k_i theta_{i,j}|| tends to infinity for every fixed nonzero integer vector k. This follows first for products of a continuous spatial test and a torus character and then for all continuous tests by uniform approximation.

These are necessary consequences at the scalar density threshold. The estimates are conditional on the covering assumption and leave the unrestricted upper constant in Erdos 241 open.
