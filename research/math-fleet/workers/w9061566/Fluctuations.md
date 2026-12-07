# Fluctuations after conditioning on a residue class

Write R(n) for the number of ordered representations of n by a set A of nonnegative integers. Suppose R is globally bounded by M. For 0<u<1 give n probability (1−u)uⁿ, let μ=E R(n), and set T=1/(1−u). All circle integrals below use Haar probability measure. The argument allows the period and the profile to vary with u.

## An explicit mean-square inequality

Let g be any q-periodic real sequence with |g|≤M and let r=√u. Put J(r)=∫|1−r e^{iθ}|⁻¹dθ/(2π). Then

    E |R(n)−g(n)|² ≥ ( max{0, √μ − M√(q/T) J(r^q)} )².              (1)

To see this, write F(z)=∑_{a∈A} zᵃ and G(z)=∑_{n≥0}g(n)zⁿ. The coefficients of F² are R(n). On the circle of radius r, Parseval yields ||F²||₁=||F||₂²=F(u)=√(Tμ). Write G(z)=P(z)/(1−z^q), where P(z)=∑_{j<q}g(j)z^j. Average |P(rz)|² over the q points z on the unit circle satisfying z^q=w. Finite Fourier orthogonality gives exactly ∑_{j<q}|g(j)|²r^{2j}≤qM² for each w. Cauchy–Schwarz on each fiber therefore gives ||G||₁≤√q M J(r^q). Apply ||F²−G||₂≥||F²−G||₁≥||F²||₁−||G||₁ and Parseval for F²−G. Multiplication by √(1−u) gives (1).

As q/T→0, 1−r^q is comparable to q/T, since r^q=(1−1/T)^{q/2}. The circle estimate |1−v e^{iθ}|²=(1−v)²+2v(1−cos θ) gives J(v)=O(1+log(1/(1−v))). Thus the error term is O(M√(q/T)(1+log(T/q)))=o(1).

Take any positive integer q=o(T) and choose g to be the conditional mean of R given n modulo q under the geometric distribution. It is q-periodic and bounded by M. Uniformly for such a sequence of periods, (1) gives

    E Var(R | n mod q) ≥ μ−o(1).                                    (2)

This includes any fixed period. It also permits a different period and a different conditional mean at every scale. At the opposite extreme, repeating the first q values gives a q-periodic predictor with squared error at most M²u^q. Thus a uniform positive residual cannot persist when q/T→∞.

## Consequences for an asymptotic basis

Assume in addition that all sufficiently large integers are represented. For the asymptotic conclusions it suffices that M bounds all sufficiently late counts. The finitely many earlier counts give a finite global bound for (1) and (2), and contribute o(1) to the bounded moments below. Outside finitely many targets and the sparse dilate {2a:a∈A}, R is an even integer in [2,H] where H=2⌊M/2⌋. The exceptional geometric probability is o(1). Indeed the finitely many targets contribute O(1/T); the dilate contributes (1−u)F(u²)≤(1−u)√(M/(1−u²))=O(T^{-1/2}). All values are uniformly bounded, so their contribution to any fixed quadratic moment tends to zero.

Writing m_q=E(R | n mod q), expand the identity for total variance to obtain

    E[(R−2)(H−R)] + Var(m_q) + μ ≤ (H−μ)(μ−2) + o(1).              (3)

Here E[(R−2)(H−R)]≥−o(1). Thus every accumulation point m of μ satisfies (H−m)(m−2)≥m. For H=6, which includes caps 6 and 7, this requires 3≤m≤4. More precisely, outside the exceptional set the product (R−2)(6−R) is 4 exactly at R=4 and zero at the two other levels. Completing the square in (3) yields

    4 Pr(R=4) + Var(m_q) + (μ−7/2)² ≤ 1/4 + o(1).                   (4)

Let p_j be an accumulation value of Pr(R=j), along a subsequence where μ→m and all three level probabilities converge. Then p₄≤[1/4−(m−7/2)²]/4≤1/16 and p₆=(m−2)/4−p₄/2. Substituting the first bound in the second gives a lower bound increasing on [3,4], with value 1/4 at m=3. Likewise p₂=(6−m)/4−p₄/2 is bounded below by a decreasing function on [3,4] whose value at m=4 is 1/2. Thus liminf Pr(R=6)≥1/4 and liminf Pr(R=2)≥1/2. These Abel estimates also give positive ordinary lower densities. For example choose u=1−2/N. For any level set S, its geometric probability is at most (2/N)|S∩[0,N)|+uᴺ. Therefore the lower ordinary density of R=6 is at least (1/4−exp(−2))/2, and that of R=2 is at least (1/2−exp(−2))/2. Existence of an ordinary density is not required.

There is a positive-density conclusion for every possible finite cap H≥6. Let p=Pr(R≥6) and substitute the constant profile g=3 in (1). Then E[(R−3)²−R]≥−o(1). On levels 2 and 4 the integrand is respectively −1 and −3. On all even levels from 6 through H it is at most (H−3)²−H, since the quadratic is increasing there. The exceptional mass remains negligible. It follows that

    liminf Pr(R≥6) ≥ 1/[(H−2)(H−5)].

Writing a for the right hand side, choose any c>log(1/a) and set u=1−c/N. The same truncation argument gives lower ordinary density at least (a−exp(−c))/c>0 for the set of targets with at least six ordered representations. This is a conditional strengthening of an infinitely-often lower bound: it uses a global cap, and the density bound depends on that cap.

The leading variance obstruction is analytical and applies to arbitrary membership sets. For a constant profile, the circle-norm comparison is already present in equations (3)–(7) of Csaba Sándor’s [A Note on a Conjecture of Erdős–Turán](https://math.bme.hu/~csandor/Publications/ErdosTuran.pdf). Li and Zhang explicitly obtain the 1/16 obstruction for the fourfold level under an eventual cap of seven. Their cap-seven discussion also uses the numerical masses 5/8, 0, 3/8 that appear in the test below. The scalar constraints and their numerical example are prior work. Our argument retains the explained variance in an arbitrary q-periodic predictor, with q=o(T), and verifies that testing these periods still permits a bounded numerical profile. See Huixi Li and Zihan Zhang, [An Improvement of Konstantoulas’ Density Constant](https://doi.org/10.4064/aa260528-23-7), Acta Arithmetica 225 (2026), 187–197, and the [preprint](https://arxiv.org/abs/2605.30922). The variable-period inequality is recorded with its hypothesis and proof for use in the remaining unrestricted problem.

## A restriction on the summands modulo q

The variance of the predicted means also measures nonuniformity of A itself. Write p_j=∑_{a∈A, a≡j mod q} u^a/F(u), and let w_j=(1−u)u^j/(1−u^q) be the geometric probability of residue j. Multiplying the two weighted series shows exactly that E[R·1_{n≡j}]=μ(p*p)_j, where the convolution is cyclic modulo q. Consequently

    Var(m_q)=μ² (∑_j (p*p)_j²/w_j−1).

For q=o(T), all w_j are (1+O(q/T))/q. The sum on the right is bounded uniformly, since m_q lies in [0,M] and μ≥2−o(1). With p̂(t)=∑_j p_j exp(2πitj/q), finite Fourier Parseval gives q∑(p*p)_j²=∑_t |p̂(t)|⁴ and p̂(0)=1. Condition (4) therefore becomes, for caps six and seven,

    μ² ∑_{t=1}^{q−1}|p̂(t)|⁴ + 4 Pr(R=4) + (μ−7/2)² ≤ 1/4+o(1).

Thus a modulus along which the weighted distribution of summands has substantial fourth Fourier moment consumes the same bound as the frequency of fourfold representations. This identity uses the fact that R is a self-convolution, a condition separate from the variance test on numerical profiles below.

A single frequency need not be rational. For a real θ possibly depending on u, set Z(n)=exp(inθ) and m_θ=E Z=(1−u)/(1−u exp(iθ)). If T times the distance from θ to 2πℤ tends to infinity, then m_θ=o(1). Consider the complex least-squares predictor in the span of 1 and Z. Its coefficients are bounded uniformly in this regime because 1−|m_θ|²→1 and R is bounded. Each basis sequence has radial generating series with L¹ norm J(r). The same circle comparison as (1) therefore gives residual squared error at least μ−o(1). The explained variance is exactly |E[R conjugate(Z)]−μ conjugate(m_θ)|²/(1−|m_θ|²). Since E[R Z]=(1−u)F(u exp(iθ))², the explained variance is μ²|F(u exp(iθ))/F(u)|⁴+o(1). Under caps six or seven this quantity can replace Var(m_q) in (4). Maximizing [1/4−(μ−7/2)²]/μ² for 3≤μ≤4 gives 1/48, attained at μ=24/7. Hence the magnitude of the normalized Fourier coefficient is at most 48^{-1/4}+o(1) at every such sequence of off-zero frequencies.

## A limit of the variance argument

The conditional variance requirement (2), including all sublinear periods simultaneously, is consistent with a bounded integer profile. The following calculation isolates the role of the convolution structure in further work.

Let Yₙ be independent random variables taking values 6 and 2 with probabilities 3/8 and 5/8. Their ordinary mean is m=7/2 and variance is σ²=15/4. For a fixed realization and geometric weights wₙ=(1−u)uⁿ, let P_j be the weight of residue class j modulo q, and let h_j be the weighted mean in that class. Put D_q=∑P_j(h_j−m)². Inside a class, the normalized weights are (1−v)v^k with v=u^q. Independence gives

    E_random D_q = σ²(1−v)/(1+v).

Changing a single Yₙ changes D_q by at most 32 wₙ, since h_j stays in [2,6]. The sum of the squares of these bounded differences is at most 1024/T. The bounded-differences inequality therefore gives an exponential tail exp(−c ε² T) for errors exceeding ε, uniformly in q (up to an absolute factor). The countable-variable form follows by truncating and passing to the limit. A union bound for q≤T and Borel–Cantelli at integer T show that the discrepancies D_q−E_random D_q tend to zero uniformly over q≤T almost surely. Hence, for every q=o(T), D_q→0 on the same event.

The weighted second moment around m tends to σ² by the strong law and Abel summation. Its decomposition into D_q and within-class variance gives E_ν Var(Y | n mod q)→15/4 for every q=o(T), while E_ν Y→7/2. These conclusions extend from integer to real T. Geometric weight laws at T and ⌊T⌋ differ in ℓ¹ by O(1/T), using ∑|∂_u wₙ|≤2/(1−u); each bounded predictor has uniformly bounded squared error, so the infimum defining within-class variance changes by O(1/T).

Thus the asymptotic necessary inequality (2) holds with a positive margin for bounded profiles even when tested at every sublinear period. This synthetic profile is used only to test what follows logically from (2). Enforcing the coefficient identity R=[zⁿ]F² for a zero-one series F remains essential.
