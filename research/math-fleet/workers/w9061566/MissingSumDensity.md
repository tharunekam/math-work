# A quantitative improvement to the missing-sum density threshold

Let A be any subset of the nonnegative integers, let R(n) count the ordered representations n=a+b in A, and put E={n:R(n)=0}. Write d for the upper ordinary density of E. If R(n)≤5 for every sufficiently large n, then

    d ≥ 7/32 + 1/100000000.

In particular, below this density there are infinitely many targets with at least six ordered representations. Theorem 1 of Li and Zhang, *An improvement of Konstantoulas’ density constant*, Acta Arithmetica 225 (2026), 187–197, gives the threshold 7/32. The additional term here comes from counting integer summand pairs at a prescribed range of differences. [Published paper](https://doi.org/10.4064/aa260528-23-7)

## Generating functions and an estimate that retains the differences

For 0<u<1 set T=(1−u)⁻¹, r=√u, F(z)=∑_{a∈A} zᵃ, and let Eᵤ denote expectation for weights uⁿ/T. Define μ=EᵤR=F(u)²/T, V=Varᵤ(R), and p₀=Prᵤ(R=0). We may assume d≤11/50, since otherwise the conclusion already holds. Partial summation gives p₀≤d+o(1) as T→∞: indeed the normalized Abel mean equals (1−u)²∑_{n≥0}|E∩[0,n]|uⁿ, and the prefix counts are eventually at most (d+ε)(n+1) for every ε>0. In particular μ≥1−p₀ is bounded below away from zero. An eventual cap gives a finite global cap. The set 2A of diagonal targets has geometric mass F(u²)/T=O(T⁻¹ᐟ²). All other sufficiently late counts lie in {0,2,4}, so the even-level identity gives

    8p₀ = 8−6μ+μ²+V+o(1).                                           (1)

For h≥1 set Dₕ=∑_{a,a+h∈A}uᵃ, cⱼ=4⁻ʲ binom(2j,j), and bₕ=μ∑_{j≥0}cⱼcⱼ₊ₕuʲ. With normalized Haar measure on the unit circle put

    L(z) = (|F(rz)|²−μ/|1−rz|)/F(u).

The pointwise reverse triangle inequality gives ∫L²≤V/μ by Parseval applied to F(rz)²−μ/(1−rz). Also ∫L=1−o(1): the constant Fourier coefficient of |F(rz)|² is F(u), and the circle average of |1−rz|⁻¹ is O(1+log T), whereas F(u) is bounded below by a positive multiple of √T. The binomial expansion of (1−rz)⁻¹ᐟ² gives the hth coefficient of L as rʰ(Dₕ−bₕ)/F(u). The negative coefficients equal the positive ones. Another application of Parseval therefore gives

    V−μ ≥ (2/T)∑_{h≥1}uʰ(Dₕ−bₕ)² − o(1).                         (2)

Here μ is bounded. The integral formula cⱼ=(2/π)∫₀^{π/2}cos(x)²ʲ dx and cos(x)≤exp(−x²/2) give cⱼ≤1/√(πj) for j≥1. Thus bₕ≤μ√(T/(πh)).

Equations (1) and (2) imply 8p₀≥7/4+(μ−5/2)²−o(1). As p₀≤11/50+o(1), this yields 12/5−o(1)≤μ≤13/5+o(1).

## A positive amount of discrepancy

Take a in A∩[0,T/40] and b in A∩((29/10)T,(17/2)T]. Their difference h=b−a lies between 23T/8 and 17T/2. Hence

    uᵃ−bₕ ≥ exp(−1/40)−(13/5)/√(23π/8)−o(1) > 11/100

for large T. For kₕ such ordered pairs of difference h, Dₕ≥kₕu^{T/40}. If kₕ≥1 then Dₕ−bₕ≥(11/100)kₕ. Consequently (Dₕ−bₕ)²≥(11/100)²kₕ for every h, including kₕ=0.

Write A(x)=|A∩[0,x]|. There are at least (39/50−o(1))x represented targets up to x. Each unordered pair covers at most one target, so A(x)(A(x)+1)/2≥(39/50−o(1))x. In particular A(T/40)>(197/1000)√T for large T. We also have A(y)²≤8y+o(y): all ordered pairs below y have sums at most 2y, with at most four representations per target outside the finitely many initial sums and the O(√y) diagonal targets. The latter count follows first from the crude global-cap estimate A(y)=O(√y).

At least ((39/50)(17/2)−29/5−o(1))T=(83/100−o(1))T represented targets lie in ((29/5)T,(17/2)T]. For each one, choose its larger summand as b. Then b belongs to the second interval and the other summand is at most 17T/2. Distinct target sums give distinct pairs, so the second interval contains at least (83/(100√68)−o(1))√T>(1/10)√T members. It follows that ∑kₕ>(197/10000)T.

Finally uʰ≥exp(−17/2)−o(1)>1/5000 on these gaps for large T. Substituting in (2) and completing the square in (1) gives

    liminf p₀ ≥ 7/32 + (1/4)(1/5000)(11/100)²(197/10000)
              = 7/32 + 23837/2000000000000
              > 7/32 + 1/100000000.

The inequality d≥liminf p₀ finishes the proof. This strengthens a finite density threshold under an eventual cap of five. The unrestricted Erdős–Turán conjecture allows arbitrarily large finite caps.
