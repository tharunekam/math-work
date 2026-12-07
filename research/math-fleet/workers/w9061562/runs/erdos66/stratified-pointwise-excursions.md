# Typical stratified prefix rounding still has pointwise excursions

Use the independent one-per-stratum construction and the exact registered fractional profile p of [the stratified rounding theorem](stratified-quadratic-rounding.md). Put c=π/4. Almost surely, every sufficiently late short band

    [N, N+floor(N^(1/10))],       N=2^m,

contains both positive and negative excursions of (r_A(n)−c log N)/log N bounded away from zero. More precisely, for each fixed u>0 with I=(c/2)(u log u−u+1)<1/10, every such band contains order N^(1/10−I)/sqrt(log N) points where r_A(n)=uc log N+O(1). Here the upper bound on the count refers to the specific cross-pair event below; that event alone gives the stated lower bound for the displayed O(1) window, and a finite union over adjacent counts gives the corresponding upper bound for any fixed width. This quantifies an obstruction to independent choices within the prescribed consecutive strata. It does not exclude exceptional coordinated choices.

Let S be the last physical stratum boundary at or below N/2. Its distance from N/2 is O(L), L=sqrt(N/log N). Condition on the choices in all strata below S, and for each target n in the band count unordered cross pairs W_n with low endpoint i<S and high endpoint y=n−i≥S. There are no low-low pairs. The endpoints of a high-high pair both lie in [S,n−S], an interval of length O(L) near N/2. It contains O(1) selected points by the deterministic prefix discrepancy and its O(1) prescribed mass. Thus r_A(n)=2W_n+O(1), uniformly in every outcome, n and N.

In each high stratum C the single random draw creates at most one cross pair for target n. Let u_{C,n} be its conditional probability. Write Λ_n=Σ_{0≤i<S} p_i p_{n−i}. Its difference from one half of the full convolution is O(L log N/N): the omitted middle terms and possible diagonal are near n/2. The bounded-error beta sum in [the interval proof](local-window-energy.md) applies also to sqrt((1+log(i+1))/(i+1)), since the same weighted logarithmic error estimate is O(1). Thus Λ_n=(c/2)log N+O(1). Uniformly over the low selections,

    Σ_C u_{C,n}=Σ_{i<S}a_i q_{n−i}=Λ_n + O(N^(-1/2)(log N)^(3/2)).

Indeed at a high endpoint q−p=O(log N/N), and the number of low selections is O(sqrt(N log N)); then Abel summation with p_{n−i} on i<S costs O(sqrt(log N/N)). The largest u_{C,n} is O(N^(-1/4)(log N)^2). A relevant high stratum has length O(L) and q_y=O(sqrt(log N/N)); its reflected interval contains at most O(1+Σ_{i≤O(L)}p_i)=O(sqrt(L log N)) low selections by monotonicity and the prefix discrepancy.

For two distinct targets n,m in the band let v_C be the conditional probability that C's single draw makes cross pairs for both. By independence between distinct low strata and exclusivity within one stratum,

    E_low Σ_C v_C ≤ O(sqrt(log N/N)) Σ_{0≤i≤2N}q_i q_{i+|m−n|}
                  = O(N^(-1/2)(log N)^(5/2)).

The last bound follows by Cauchy–Schwarz and Σ_{i≤3N}q_i²=O(log² N). Boundary indicators in the sum only decrease it.

On the unit torus the conditional probability generating function for the two counts is the product, over high strata, of

    1+(z−1)u_{C,n}+(w−1)u_{C,m}+(z−1)(w−1)v_C.

Compare each factor to exp((z−1)u_{C,n}+(w−1)u_{C,m}). Both have modulus at most one. Their difference is at most an absolute constant times v_C+(u_{C,n}+u_{C,m})², by expansion of the exponential. Telescoping products, averaging the conditional expectations, and replacing conditional means by Λ_n,Λ_m give a uniform O(N^(-1/4)(log N)^3) difference between the unconditional characteristic function and that of two independent Poissons with these means. Torus Fourier inversion gives the same additive error at each lattice point. The one-target formula follows identically.

Set k=floor((cu/2)log N), h=N^(−I)/sqrt(log N), and let Y count targets in the band with W_n=k. The Poisson mass at k for each Λ_n is comparable to h by Stirling, including fixed shifts of k. Write M for the band length and ε_N for the uniform additive error above. Thus E Y is comparable to Mh, and Var Y=O(Mh+M²ε_N). Since I<1/10, both 1/(Mh) and ε_N/h² decrease by a power of N. Chebyshev and Borel–Cantelli on dyadic N give Y comparable to Mh almost surely on every sufficiently late band, and even Y/E Y→1. The same proof applies to any fixed shift of k. Taking one u<1 and one u>1 with I<1/10 supplies both signs. The mixed term in the registered quadratic expansion is bounded, so the centered quadratic residual itself has positive and negative excursions of order log N almost surely. This conclusion and the uniform progression averages in the companion note hold on the same probability-one event.

This is an ordinary argument about a particular random scheme. A complete result for Erdős 66 would have to settle whether some set gives the pointwise limit.
