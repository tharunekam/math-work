# A quantitative lower bound for high representation counts without an a priori cap

Let A be any set of nonnegative integers and R(n) its ordered two-summand representation count. Suppose the upper ordinary density of missing sums is at most 7/32 + 1/10⁷. Define q(n)=(R(n)−2)(R(n)−4) when R(n)≥6, and q(n)=0 otherwise. Then

    liminf_{u→1−} (1−u) Σ_{n≥0} q(n) uⁿ ≥ 47/10⁹.                         (A)

There is no multiplicity bound in (A). In particular R(n)≥6 infinitely often. If R is eventually bounded by an integer M≥6, the set of such n has positive lower ordinary density, with the explicit bound below. The argument uses the 43 rational bins in TwoRadiusDensity.md. Their integer comparisons are verified by lean/TwoRadiusCertificate.lean.

## Proof

Write Eᵤ for expectation under Pᵤ(n)=(1−u)uⁿ. Set ε=10⁻⁷, t=47/10⁹, T=1/(1−u), μ=EᵤR, V=VarᵤR, and p₀=Pᵤ(R=0). Suppose there is a sequence u→1 with Eᵤq→L<t. Since R≤5+q pointwise, μ stays bounded on this sequence. At the second radius, positivity gives E_{u²}q ≤ (1+u)Eᵤq, hence the means at both radii stay bounded. All the series converge for each u<1 since R(n)≤n+1.

With F(z)=Σ_{a∈A}zᵃ, we have F(u)²=Tμ. An odd value of R(n) requires n∈2A, of probability (1−u)F(u²)≤F(u)/T=O(T⁻¹ᐟ²). The same statement holds at the second radius along this sequence. Put Δ=R²−6R+8·1_{R>0}. Then Δ=q whenever R∉{1,3,5}. On the three exceptional values, |Δ−q|≤3. Thus EᵤΔ=Eᵤq+o(1) at both radii. Direct expansion yields

    (μ−5/2)²+V−μ = 8p₀−7/4 + Eᵤq + o(1).                              (B)

Partial summation gives p₀≤7/32+ε+o(1). In the notation of TwoRadiusDensity.md, the Parseval inequality

    (2/T)Σ_{h≥1}uʰ(Dₕ(u)−bₕ(u))² ≤ V−μ+o(1)

continues to hold on this sequence. Its constant coefficient is F(u)−O(μ log T), and F(u)=O(√T); after squaring and dividing by T this is μ+o(1). The norm on the other side is bounded by TV using the reverse triangle inequality. No global bound on R enters this argument. In particular V−μ≥−o(1). At u² replace T by T₂=T/(1+u). It follows from (B) that the squared deviations of the means from 5/2 are at most 8ε+2L+o(1) at both radii. As 8ε+2t < 10⁻⁶, both means eventually lie between 2.499 and 2.501.

Let U₁=T⁻¹Σ uʰ(Dₕ(u)−bₕ(u))² and U₂=T⁻¹Σ u²ʰ(Dₕ(u²)−bₕ(u²))². Equations (B) and Parseval give

    U₁ ≤ 4ε + Eᵤq/2 + o(1),
    U₂ ≤ (4ε + E_{u²}q/2)/(1+u) + o(1) ≤ 2ε + Eᵤq/2 + o(1).

The binwise lower bound in TwoRadiusDensity.md requires only the stated intervals for the two means and the inequality Dₕ(u²)≤Dₕ(u)². Therefore

    26585/10¹⁰ ≤ liminf (U₁+10U₂) ≤ 24ε+11L/2.

But 24ε+11t/2 = 26585/10¹⁰ exactly. This contradicts L<t and proves (A).

## Two ordinary partial-sum consequences

Suppose first that R≤M eventually with M≥6. Let C=(M−2)(M−4), ρ=t/C, and H(N)=#{0≤n≤N:R(n)≥6}. The finite exceptional set contributes o(1) to geometric means. Hence (A) gives liminf Pᵤ(R≥6)≥ρ. Put s=log(2/ρ), T=N/s, and u=1−1/T. The mass beyond N is u^{N+1}≤e^{-s}=ρ/2 and the mass of the first H(N) exceptional targets is at most H(N)/T. Consequently

    liminf H(N)/(N+1) ≥ ρ/(2 log(2/ρ)).

For arbitrary A, take T=N/(4 log(N+2)). Since q(n)≤(n+1)², the contribution of n>N to Eᵤq is at most u^{N+1}[(N+2)²+2(N+2)T+2T²]=O(N⁻²). The remaining contribution is at most (1/T)Σ_{n≤N}q(n). It follows that

    liminf_{N→∞} (4 log(N+2)/N) Σ_{n≤N}q(n) ≥ t.

All three statements allow missing sums and concern the distribution of representation counts ≥6. The unrestricted Erdős–Turán conjecture asks for unbounded representation counts for every cofinite additive basis.
