# Quantitative gauges for a prescribed square-root band

Use the true shell weights, finite upper-density class E_K, fixed terminal height bound H^C, positive share threshold s, and dyadic scales H=2^j of terminal-spatial-sieve.md. Replace the prime condition there by

    |log₂ P⁺(m) − j/2| ≤ b_j,

for predetermined b_j≥0. If the corresponding sum has positive limsup harmonic mean at level s, the following hold on each fixed uniform class.

* When b_j≤B j^(1−γ) eventually, with fixed 0<γ≤1, the set has zero Hausdorff measure with gauge r exp(c (log(1/r))^γ) for some c>0. At γ=1 this is a strict Hausdorff dimension drop.
* When b_j≤B j/(log j)^β eventually, with fixed β>0, the set has zero Hausdorff measure with gauge r exp(c (log log(1/r))^(1+β)) for some c>0.

The constant c depends on the parameters of the uniform class. Upon taking countable unions one still has zero measure for gauges with the positive constant c replaced by any prescribed factor tending to zero. Each statement allows smaller or x-dependent bands by containment in the indicated deterministic upper envelope.

## A variable mesh

The proof of (6) in the main paper works with a dyadic coarse cell at level m_j=j−d_j. Assume b_j=o(j), d_j=o(j), and d_j≥K₁(b_j+1) with K₁ sufficiently large. The real interval inspected for a prime in a block [P,2P) has length at most a constant times P²2^(−j+d_j). This reference length is at least 2^(d_j−2b_j−2) and is o(P). The number of prime blocks is at most 2b_j+3. The envelope count and all-parent cylinder estimate (5) therefore give for every such coarse cell

    E_Leb(1_(A_j) | F_(j−d_j)) ≤ C₂(b_j+1)/[τ(d_j−2b_j−2)].

Thus any fixed conditional mean ε>0 can be obtained by making K₁ large, independently of j. The same bound holds when d_j=O(1) after the minimum K₁ is chosen sufficiently large. Choose ε so small that the bounded-conditional-mean exponential estimate in the main paper gives a strictly positive deviation exponent for the fixed activity fraction implied by s.

Write u_t for the following increasing integer levels, disregarding finitely many initial terms. The constant D is chosen sufficiently large relative to B,K₁ and γ or β.

    b_j≤B j^(1−γ):            u_t=ceil((D t)^(1/γ)).
    b_j≤B j/(log j)^β:       u_t=ceil(exp((D t)^(1/(1+β)))).

Take d_j to be the ceiling of K₁ times one plus the prescribed upper envelope. In the first case u_t−u_(t−1) is asymptotic to (D/γ) u_t^(1−γ) for γ<1, with bounded-scale rounding at γ=1 (choose integer D there). In the second case the asymptotic is [D/(1+β)]u_t/(log u_t)^β. In both cases u_(t+1)/u_t→1 and for every u_t≤j<u_(t+1) one has j−d_j≥u_(t−1) for all sufficiently large t.

Form the averages Y_t over u_t≤j<u_(t+1), with weights 1/j normalized by w_t=Σ1/j on that block. Their conditional means given F_(u_(t−1)) are at most ε, and they are measurable at level u_(t+1). Positive upper harmonic density over j implies positive upper ordinary mean for Y_t. In the first case w_t∼1/(γt); in the second w_t is asymptotic to a positive constant times t^(−β/(1+β)). The reference sequences are decreasing, their sums diverge, and the last incomplete block is negligible. Abel summation shows that an eventual upper bound b on all ordinary prefix averages forces the same upper bound on the limsup weighted average. Replacing w_t by its asymptotically equivalent reference does not affect bounded averages.

Separate the two parities of t. The tower and exponential estimate in the main paper now bound the measure of cells with the required upper ordinary activity, at block horizon T, by O(exp(−c₃T)) along the corresponding limsup cover events, with c₃>0. Those cells have length r_T=2^(−u_T), allowing a one-block endpoint shift. In the first case (log(1/r_T))^γ is asymptotic to a fixed positive multiple of T. In the second the analogous quantity is (log log(1/r_T))^(1+β). Taking c small enough makes the sum of the gauge costs finite and the limsup gauge measure zero.

## The earlier critical terminal envelope

The shell shape studied in critical-short-mean-threshold.md requires, for L=log m,

    1≤m/T_m≤exp(L/(log L)^α),     |log(P⁺(m)/√m)|≤L/(log L)^β.

On H<T_m≤2H this implies log m∼log H and |log(P⁺(m)/√H)|≪log H/(log log H)^min(α,β). The second quantitative gauge therefore applies with exponent min(α,β), for every α,β>0, to the actual finite-upper-density centres where this sector carries a positive logarithmic share. This is a pointwise exceptional-set conclusion about the true microscopic kernel, beyond the unconditioned integrability threshold α+β>1. A set of zero measure for these gauges can still contain individual candidates.
