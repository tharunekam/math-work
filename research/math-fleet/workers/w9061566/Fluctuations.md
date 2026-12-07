# Fluctuations after conditioning on a residue class

Write R(n) for the number of ordered representations of n by a set A of nonnegative integers. Suppose R is globally bounded by M. For 0<u<1 give n probability (1−u)uⁿ, let μ=E R(n), and set T=1/(1−u). All circle integrals below use Haar probability measure. The argument allows the period and the profile to vary with u.

## An explicit mean-square inequality

Let g be any q-periodic real sequence with |g|≤M and let r=√u. Put J(r)=∫|1−r e^{iθ}|⁻¹dθ/(2π). Then

    E |R(n)−g(n)|² ≥ ( max{0, √μ − M√(q/T) J(r^q)} )².              (1)

To see this, write F(z)=∑_{a∈A} zᵃ and G(z)=∑_{n≥0}g(n)zⁿ. The coefficients of F² are R(n). On the circle of radius r, Parseval yields ||F²||₁=||F||₂²=F(u)=√(Tμ). Write G(z)=P(z)/(1−z^q), where P(z)=∑_{j<q}g(j)z^j. Average |P(rz)|² over the q points z on the unit circle satisfying z^q=w. Finite Fourier orthogonality gives exactly ∑_{j<q}|g(j)|²r^{2j}≤qM² for each w. Cauchy–Schwarz on each fiber therefore gives ||G||₁≤√q M J(r^q). Apply ||F²−G||₂≥||F²−G||₁≥||F²||₁−||G||₁ and Parseval for F²−G. Multiplication by √(1−u) gives (1).

As q/T→0, 1−r^q is comparable to q/T, since r^q=(1−1/T)^{q/2}. The circle estimate |1−v e^{iθ}|²=(1−v)²+2v(1−cos θ) gives J(v)=O(1+log(1/(1−v))). Thus the error term is O(M√(q/T)(1+log(T/q)))=o(1).

Take any positive integer q=o(T) and choose g to be the conditional mean of R given n modulo q under the geometric distribution. It is q-periodic and bounded by M. Uniformly for such a sequence of periods, (1) gives

    E Var(R | n mod q) ≥ μ−o(1).                                    (2)

This includes any fixed period. It also permits a different period and a different conditional mean at every scale.

## Consequences for an asymptotic basis

Assume in addition that all sufficiently large integers are represented. Outside finitely many targets and the sparse dilate {2a:a∈A}, R is an even integer in [2,H] where H=2⌊M/2⌋. The exceptional geometric probability is o(1). Indeed the finitely many targets contribute O(1/T); the dilate contributes (1−u)F(u²)≤(1−u)√(M/(1−u²))=O(T^{-1/2}). All values are uniformly bounded, so their contribution to any fixed quadratic moment tends to zero.

Writing m_q=E(R | n mod q), expand the identity for total variance to obtain

    E[(R−2)(H−R)] + Var(m_q) + μ ≤ (H−μ)(μ−2) + o(1).              (3)

Here E[(R−2)(H−R)]≥−o(1). Thus every accumulation point m of μ satisfies (H−m)(m−2)≥m. For H=6, which includes caps 6 and 7, this requires 3≤m≤4. More precisely, outside the exceptional set the product (R−2)(6−R) is 4 exactly at R=4 and zero at the two other levels. Completing the square in (3) yields

    4 Pr(R=4) + Var(m_q) + (μ−7/2)² ≤ 1/4 + o(1).                   (4)

Let p_j be an accumulation value of Pr(R=j), along a subsequence where μ→m and all three level probabilities converge. Then p₄≤[1/4−(m−7/2)²]/4≤1/16 and p₆=(m−2)/4−p₄/2. Substituting the first bound in the second gives a lower bound increasing on [3,4], with value 1/4 at m=3. Likewise p₂=(6−m)/4−p₄/2 is bounded below by a decreasing function on [3,4] whose value at m=4 is 1/2. Thus liminf Pr(R=6)≥1/4 and liminf Pr(R=2)≥1/2. These Abel estimates also give positive ordinary lower densities. For example choose u=1−2/N. For any level set S, its geometric probability is at most (2/N)|S∩[0,N)|+uᴺ. Therefore the lower ordinary density of R=6 is at least (1/4−exp(−2))/2, and that of R=2 is at least (1/2−exp(−2))/2. Existence of an ordinary density is not required.

There is a positive-density conclusion for every possible finite cap H≥6. Let p=Pr(R≥6) and substitute the constant profile g=3 in (1). Then E[(R−3)²−R]≥−o(1). On levels 2 and 4 the integrand is respectively −1 and −3. On all even levels from 6 through H it is at most (H−3)²−H, since the quadratic is increasing there. The exceptional mass remains negligible. It follows that

    liminf Pr(R≥6) ≥ 1/[(H−2)(H−5)].

Writing a for the right hand side, choose any c>log(1/a) and set u=1−c/N. The same truncation argument gives lower ordinary density at least (a−exp(−c))/c>0 for the set of targets with at least six ordered representations. This is a conditional strengthening of an infinitely-often lower bound: it uses a global cap, and the density bound depends on that cap.

The leading variance obstruction is analytical and applies to arbitrary membership sets. For a constant profile, the circle-norm comparison is already present in equations (3)–(7) of Csaba Sándor’s [A Note on a Conjecture of Erdős–Turán](https://math.bme.hu/~csandor/Publications/ErdosTuran.pdf). The fixed-cap parity estimates are also close to the work of Konstantoulas and to Li and Zhang, [An Improvement of Konstantoulas' Density Constant](https://arxiv.org/abs/2605.30922). We make no priority claim for the constant-profile specialization. The variable-period inequality is recorded with its hypothesis and proof for use in the remaining unrestricted problem.
