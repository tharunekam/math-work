# A growing uniform set of coefficients of the original conjecture

For n≥3, write r=2n−2, D=nr, let F be the original normalized polynomial, and select any two distinct coordinates a,b. Let Q=(∂_bF−∂_aF)/(b−a). All expectations below are finite sums except for the optional Poisson interpretation of the Touchard moments.

**Theorem.** Put x_i=z+w_i, with the w_i independent variables. Every coefficient of Q of total w-degree d satisfying 16d²≤n is nonnegative. Consequently every coefficient of the original fully ordered G of total degree at most 2+⌊√n/4⌋ in y_1,…,y_{n−1} is nonnegative (indexing starts at y_0).

Use the factored divided-difference formula in ../structural/TWO_CHAIN_REDUCTION.md. In normalized scale its power-sum block is

    L=r h_{n−2}(a,b)(T/n)^(r−1)

and its sole subtracted block is

    Z=2n 2^(−n) h_r(a,b) P² H((ab)²).

All other blocks have nonnegative ordinary coefficients. At the all-ones point L has mass L_0=r(n−1) and Z has mass Z_0=n(2n−1)/2. Their ratio is

    ρ=Z_0/L_0=n(2n−1)/(2n−2)².

Since h_{n−2}(z+w_a,z+w_b) ≥ (n−1)z^{n−2} coefficientwise, the L block normalized coefficient at w^m, multiplied by ∏m_i!, is at least

    E ∏_i (nK_i)_(m_i),

where K is multinomial with r−1 trials, n equal categories and (v)_(j)=v(v−1)…(v−j+1), interpreted at integral v≥0. Here d=Σm_i and homogeneity fixes the z exponent.

Define M_j = Σ_t {j brace t} 2^t, with {j brace t} the Stirling numbers of the second kind. These are the power moments of a Poisson variable of mean 2. For d≥1 with 16d²≤n, the elementary pointwise inequality (nK_i)_(m_i) ≥ (n−d+1)^{m_i} K_i^{m_i} applies, with obvious conventions when K_i=0. Expanding ordinary powers in falling factorials yields mixed factorial moments (r−1)_t/n^t, where t≤d is the sum of all chosen factorial orders. Since each factor of (r−1)_t is at least r−d,

    (r−1)_t/n^t ≥ 2^t (1−(d+2)/(2n))^d.

It follows that the normalized L coefficient in factorial units is at least

    n^d [(1−(d−1)/n)(1−(d+2)/(2n))]^d ∏_i M_{m_i}
    ≥ n^d (1−3d²/(2n)) ∏_i M_{m_i}.

The last inequality is the union bound 1−∏(1−v_i)≤Σ v_i, applied to the 2d factors.

To bound Z, take independent fair bits C_i on the n−2 coordinates other than a,b, let S=Σ C_i, and independently let J be uniform on {0,…,r}. The exponent vector E of normalized Z has entries

    E_i=2n+2S−2n C_i     (other coordinates),
    E_a=2S+J,    E_b=2S+r−J.

This follows by selecting the complementary summand exactly when C_i=1 in H. Let ξ=(2S−(n−2))/n and use the baseline variables

    V_i=3−2C_i,    V_a=1+J/n,    V_b=1+(r−J)/n.

For each coordinate, E_i/n = V_i+ξ−2/n ≤ V_i(1+ξ_+), since V_i≥1. Hence the normalized Z coefficient in factorial units is at most

    n^d E[(1+ξ_+)^d ∏_i V_i^{m_i}].

The product over nonpair coordinates is decreasing in the independent bits; (1+ξ_+)^d is increasing. The elementary product-measure correlation inequality in opposite directions therefore bounds their joint mean by the product of their means. It follows by induction on the independent coordinates, using in one variable (f(x)−f(y))(g(x)−g(y))≤0. The two pair factors are also oppositely monotone in J and have the same product upper bound. Each remaining factor has moment (1+3^m)/2. The variables V_a,V_b lie in [1,3] with means <2, hence have moments no greater than (1+3^m)/2 by convexity and the chord through 1 and 3 (also valid for m=0). Finally

    (1+3^m)/2 ≤ M_m    for every m≥0.

Indeed M_0=1, and the Poisson binomial-shift recurrence M_{m+1}=2Σ_{j=0}^m binom(m,j) M_j follows, for example, from the exponential generating function exp(2(e^t−1)). Induction bounds this below by 2^m+4^m. This is at least (1+3^{m+1})/2 directly for m=0,1 and because 2·4^m≥3^{m+1} for m≥2.

The law of ξ is symmetric. Since E[e^{d|ξ|}]≤2E[e^{dξ}], we obtain

    E[(1+ξ_+)^d] ≤ E[e^{dξ_+}] = (1+E[e^{d|ξ|}])/2
                   ≤ 1/2 + E[e^{dξ}]
                   = 1/2 + cosh(d/n)^(n−2)
                   ≤ 1/2 + exp(d²/(2n)).

The last bound follows from cosh u≤exp(u²/2), directly by power series. For d≥1 here, n≥16. The ratio ρ=(1+1/(n−1))(2+1/(n−1))/4 decreases with n, giving ρ≤124/225. Also exp(d²/(2n))≤exp(1/32)≤32/31, by the geometric-series bound. Therefore the Z block in L_0 factorial units is at most

    (124/225)(1/2+32/31) n^d ∏ M_{m_i}
    < (29/32) n^d ∏ M_{m_i}.

The L block is at least that last quantity since 1−3d²/(2n)≥29/32. For d=0 directly use ρ<1 for every n≥3, because (2n−2)²−n(2n−1)=2n²−7n+4>0 at n=3 and increases thereafter. This proves the stated Q sign with independent offsets.

For the original ordered substitution take z=y_0 and w_i=y_1+⋯+y_i, w_0=0. This preserves w/gap degree, so Q is nonnegative in all homogeneous gap degrees covered above for every pair. Write g_i=∂_i F, μ=(1/n)Σw_i. Then

    K_all=Σ_i (w_i−μ)g_i=(1/n)Σ_{i<j}(w_j−w_i)(g_j−g_i).

Telescoping g_j−g_i over adjacent pairs expresses K_all as a sum of adjacent Q times products of two homogeneous degree-one gap polynomials with nonnegative coefficients. Thus K_all has nonnegative gap-degree pieces up to 2+⌊√n/4⌋. If c_m is a coefficient of G and s=Σ_{j≥1}m_j, then

    n [y^m]K_all = ns c_m − (m_0+1) Σ_{j≥1,m_j>0} (n−j)c_{m+e_0−e_j}.

The base s=0 is zero because F(t,…,t)=0. Induction yields the asserted original coefficient region. This bound does not cover all degrees or the full original conjecture.
