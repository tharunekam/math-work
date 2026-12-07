# The first integer having many divisors below n

Write τ_n(x)=#{d≤n:d|x} for positive integers n,x. Fix 0<θ<1 and c>0. Put L=log n, D=1−θ, a=1/D. The following two-term estimate follows from the prime number theorem and a weighted count of squarefree divisors:

    max_{log x ≤ cL^a} log τ_n(x)
      = θL + [B_θ(c)+o(1)] L/log L,
    B_θ(c) = D(1−log D+D log c).

In particular, if log t_n=θL+βL/log L+o(L/log L), the least positive integer T_n(t_n) having at least t_n divisors at most n satisfies

    log T_n(t_n) ~ ((1−θ)/e)^{1/(1−θ)} exp(β/(1−θ)^2) L^{1/(1−θ)}.

The formula also applies to ceilings in t_n. This derivation concerns fixed θ, c and β as n tends to infinity.

## Upper count by a weighted divisor sum

For 0<σ<1,

    τ_n(x) ≤ n^σ ∑_{d|x} d^(−σ)
           ≤ n^σ ∏_{p|x}(1−p^(−σ))^(−1).

If x has K distinct prime factors, their product is at least the product of the first K primes. Replacing its primes by the first K also increases the last Euler product. The largest initial primorial whose logarithm is at most cL^a ends at a prime y∼cL^a, by the prime number theorem. Thus the last product is at most the product over p≤y.

Take σ=θ−v/log L with v fixed. Uniformly for σ in a compact subinterval of (0,1), partial summation of the prime number theorem gives

    ∑_{p≤y}p^(−σ) ~ y^(1−σ)/((1−σ)log y),
    ∑_{p≤y}(log p)p^(−σ) ~ y^(1−σ)/(1−σ).

The logarithm of the Euler product has the same main term as its first-power sum, since ∑_{p≤y}p^(−2σ)=o(∑p^(−σ)) uniformly on such compact subintervals. The same estimates hold with a factor log p in both sums. Since y∼cL^a, the first estimate gives

    max log τ_n(x) ≤ θL + [−v+c^D exp(av)+o(1)] L/log L.

The optimal v is D log(D/c^D). At that value c^D exp(av)=D, giving the upper constant B_θ(c).

## Squarefree primorial giving the lower count

Take x equal to the largest initial primorial with log x≤cL^a, and denote its largest prime by y. As above y∼cL^a. Independently select each p≤y with probability 1/(1+p^σ), and let S be the logarithm of the resulting divisor. Its mean is ∑_{p≤y}(log p)/(1+p^σ), a strictly decreasing continuous function of σ. Choose σ so that this mean equals L−L^(2/3).

Here σ=θ−v/log L+o(1/log L) for v=D log(D/c^D). Indeed at σ=θ−u/log L for any fixed u, the mean divided by L tends to c^D exp(au)/D by partial summation. Bracketing u on the two sides of v proves the estimate and establishes existence of the parameter.

The variance of S is at most (log y) E S =O(L log L). Chebyshev’s inequality puts probability 1−o(1) on L−2L^(2/3)≤S≤L. The probability of any particular squarefree divisor d is d^(−σ)/Z, where Z=∏_{p≤y}(1+p^(−σ)). On this interval each probability is at most exp(−σ(L−2L^(2/3)))/Z. The count of divisors in the interval is therefore at least (1−o(1))Z exp(σ(L−2L^(2/3))).

Once again log Z∼∑_{p≤y}p^(−σ). At the chosen parameter this is asymptotic to L/log y∼D L/log L. The width loss L^(2/3) is o(L/log L). This gives the lower constant D−v=B_θ(c), matching the upper.

The threshold follows by monotonicity and bracketing c on the two sides of the unique solution to B_θ(c)=β.

## An elementary one-sided estimate

The weaker order bound log T_n(n^θ)≫_θ L^{1/(1−θ)} only needs the upper Chebyshev estimate π(y)≪y/log y. Put U=log x and split the Euler logarithm at y=U. The smaller primes contribute O_θ(U^(1−σ)/log U). At most U/log U larger primes can divide x, each contributing O_θ(U^(−σ)). This proves

    log τ_n(x) ≤ σL+O_θ(U^(1−σ)/log U)

for σ in a fixed small neighborhood of θ and U sufficiently large. Set σ=θ−C/log L and consider U≤cL^{1/(1−θ)} for sufficiently small positive c. The error is at most a constant times c^(1−θ)exp(C/(1−θ)) L/log L. Choosing c small compared with C proves the one-sided order bound. Increasing C also handles lower target exponents θL−O(L/log L).
