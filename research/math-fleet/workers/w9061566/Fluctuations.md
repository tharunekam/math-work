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

In particular the limiting upper geometric probability of four ordered representations is at most 1/16. The conclusion concerns geometric averages. It neither asserts an ordinary natural density nor excludes caps of size six or larger.

The leading variance obstruction is analytical and applies to arbitrary membership sets. Csaba Sándor used related circle-norm estimates to constrain the liminf and limsup in [A Note on a Conjecture of Erdős–Turán](https://math.bme.hu/~csandor/Publications/ErdosTuran.pdf). The fixed-cap parity estimates are also close to the work of Konstantoulas and to Li and Zhang, [An Improvement of Konstantoulas' Density Constant](https://arxiv.org/abs/2605.30922). We make no priority claim for the constant-profile specialization. The variable-period inequality is recorded with its hypothesis and proof for use in the remaining unrestricted problem.
