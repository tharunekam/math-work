# Fluctuations in the optimally completed height

The published results used below concern **actual reduced residue classes**. Their conclusions can be applied unconditionally even where the same papers discuss conjectural prime statistics. The finite construction connecting these results to an optimum over the remaining row assignments is the first-collision criterion in the adjoining source. The limit laws in this note are mathematical deductions, not registered Lean theorems.

Let u tend to infinity, Q=∏_{p≤u}p, θ=φ(Q)/Q, and pick c uniformly modulo Q. Allow one arbitrary class at each of r distinct additional primes >u. Write F(c) for the maximum prefix length coverable with this initial phase and this additional set. Denote by X_H the number of old units in (c,c+H]. For any integer H≤2·min(new prime), the deterministic identity is

    {F(c)≥H} = {X_H≤r}.

Indeed the old survivors have a common parity, and any fresh odd prime can cover at most one in that window. Conversely any r survivors can be individually assigned to the r distinct rows. For r=0 the same identity holds at all H.

## A normal limit with the full reduced-residue variance

Suppose r→∞, R=r/θ and log R/log u→β∈[0,1], and (2·min(new prime)−R)θ/√r→+∞. It suffices here to replace the minimum prime by u. Then

    (θ F(c)−r) / √[(1−e^(−γ)β)r]   ⇒   N(0,1).

If 0<β≤1, for every fixed t choose integer H=(r+t√[(1−e^(−γ)β)r])/θ+O(1). The full-period variance of X_H is

    σ² ∼ Hθ λ(log H/log u) ∼ (1−e^(−γ)β)r.

For the exact identification of this variance see O. Gorodetsky, *The variance of integers without small prime factors in short intervals*, Lemma 1.5. Theorem 1.3(1), formula (1.14), gives the stated asymptotic since u≥exp((loglog H)^(5/3+ε)). Formula (1.12) gives λ(v)=1−e^(−γ)v on [0,1]; the definition by the Dickman tail gives continuity at 1 when H is a constant multiple of u from either side.

Montgomery–Soundararajan, *Primes in short intervals*, Theorem 1, equation (15), gives for fixed positive integer k a Gaussian main term for V_k(Q;H). Its equation (11) gives E[(X_H−Hθ)^k]=θ^k V_k(Q;H) and consequently σ²=θ² V_2(Q;H). After division by σ^k the error is at most a fixed power of log u times H^(−1/(7k)), which tends to zero since H=u^(β+o(1)). Gaussian moment determinacy therefore gives the normal limit for the actual old count. The short-interval identity at this H turns the event F≥H into X_H≤r. The sign reversal leaves the standard normal law unchanged. The added integer rounding costs o(√r/θ).

For the ordinary cutoff family u=⌊αx⌋ and r=π(x)−π(u), this applies with β=1 to each fixed α≥a, where a=e^γ/(2+e^γ). At equality one needs a second term, since the leading center is precisely 2ax. The effective prime number theorem and the corresponding Mertens product estimate give, for L=log x,

    r = (1−a)x/L + (1−a+a log a)x/L² + O(x/L³),
    1/θ = e^γ(L+log a)+o(1/L),
    R = 2ax + e^γ(1−a+log a)x/L + O(x/L²).

The second coefficient is negative. Thus 2u−R≫x/L≫√r/θ. This also proves the ordinary one-row-per-survivor identity F=T_(r+1)−1 except on O_A(x^(−A)) of the phases: test the stock at 2u, whose mean exceeds r by ≫x/L², then apply the earlier arbitrary even moment bound. The same centered moment bound as for α>a follows by using the two fixed endpoints R±c x/L in place of R±δx; the endpoint exceptional probabilities remain superpolynomially small. Combining uniform integrability of every normalized moment with the distributional result yields, in particular,

    E F = r/θ + o(√r/θ),
    Var F ∼ (1−e^(−γ))r/θ².

This limiting variance is smaller than the independent-point variance r/θ². The second term also permits u=⌊(a−d/L)x⌋ for every fixed d<a(a−1−log a). Beyond that clearance one cannot infer failure of the rank identity simply from the parity criterion becoming inconclusive.

## Elementary thinning in the subpower case

When H=u^o(1), H→∞, put y=H³, and write V(y)=∏_{p≤y}(1−1/p) and ρ=θ/V(y)=o(1). Eventually y<u. First reveal the random phase through y, leaving M old sites in the H-integer window. Its mean is HV(y); Hausman–Shapiro's variance bound gives Var M≤HV(y). Given any fixed set of m≤H such sites, each p>y sees them in m distinct residue classes. Its true single deletion vector hits each particular site with probability 1/p and hits two sites with probability zero. Compare independent Bernoulli deletions of probability 1/p at each site. The total variation distance at that row is exactly

    (m/p)[1−(1−1/p)^(m−1)] ≤ m(m−1)/p²

for m≥1, and zero for the empty set. Couple rows independently given the pre-sieve set. The total error probability is bounded by H² Σ_{p>H³}p^(−2)≪1/H, regardless of the particular set obtained. The resulting total count is consequently within O(1/H) in total variation of the mixture Binomial(M,ρ). Conditional independent survival probabilities multiply over all later primes.

Put μ=Hθ. E(Mρ)=μ and Var(Mρ)≤μρ. If μ→∞, the conditional mean differs from μ by o_P(√μ) and the conditional variance divided by μ tends to one. The binomial central limit theorem, uniformly when this variance tends to infinity (or its standard Berry–Esseen bound), gives (X_H−μ)/√μ⇒N(0,1). This proves the β=0 case above without a moment theorem. If μ→λ∈(0,∞), Mρ→λ in probability and the conditional binomial variable instead converges to Poisson(λ), by its generating function or the binomial Poisson bound.

For r fixed, take H=⌊t/θ⌋ with each t>0. The finite rank identity applies, so

    P(θ F(c)>t) → exp(−t) Σ_{i=0}^r t^i/i!.

Thus the limit is Gamma(r+1,1). The old-wheel exponential and joint spacing statistics have classical antecedents in C. Hooley's papers, *On the difference between consecutive numbers prime to n*, II and III (1965). We use the actual uniformly sampled phase and account for the optimize-over-future-rows step separately. If r→∞ with r=u^o(1), the normal limit instead has variance factor one. Normalizing by √r is essential in that regime.

As another consequence, for every x≥u the unrestricted-minus-prescribed deficit δ(c) dominates the old backwards waiting time A(c). For uniform c, P(A(c)≥H) is the chance of zero old survivors in a translated H-window, by symmetry. The preceding Poisson law yields

    liminf P(θ δ(c)>t) ≥ exp(−t),  t>0,
    liminf E[(θ δ(c))^k] ≥ Γ(k+1),  k>0.

The second estimate follows by tail integration on a fixed finite interval, then monotone convergence. It sharpens the simple gap mean lower bound and is compatible with F(c)/Y(x) tightly approaching one in a small-prefix regime.

## Uniformity after prescribing an earlier CRT vector

The macroscopic Gaussian height limit for α≥a is uniform after *any* prescription of all classes through v, provided P=primorial(v)=o(x). Here uniform means that every sequence of choices of those residue vectors has the preceding normal limit, with the identical arithmetic center and variance scale.

Use P | Q and represent the prescribed normalized vector by a residue b modulo P. From c uniform modulo Q form c'=c+δ modulo Q, where δ is the representative of b−c modulo P in [0,P). Each phase in the b-cylinder has exactly P preimages, so c' is exactly uniform conditional on the nominated vector. For each fixed deterministic H,

    X_H(c')−X_H(c) = [X_δ(c+H)−δθ]−[X_δ(c)−δθ].

The offset depends on c. For this reason use a maximum over all prefix lengths, not a fixed-offset estimate. For a power-of-two M≥P, the Montgomery–Vaughan fourth-moment bound implies

    ||max_{0≤j≤M} |X_j−jθ|||₄ ≪ √(Mθ)+(Mθ)^(1/4)log(2M).

In fact each initial segment decomposes into at most one dyadic subinterval at each partition level. At level l there are 2^l blocks of length M/2^l. Their maxima have fourth moment bounded by the sum of the individual fourth moments, at most a constant times Mθ+(Mθ)²2^(−l), without independence. Sum their fourth-root bounds over levels and use the triangle inequality. Uniform c makes every translated block have the same moments. Apply this both at c and at c+H. Choose M within a factor 2 of max(P,√x); then M=o(x) and the resulting error is o(√(xθ)) uniformly in b. At the heights H occurring in the inverse-distribution calculation, σ≈√(xθ), so Slutsky's theorem yields the same Gaussian for the conditional counts. The exact finite height event then gives the same limit for F on that cylinder. This argument only asserts a conditional distributional limit; no sup over all b is taken inside a single random realization.

Thus almost every completion of each such very early prescription has the stated linear height and a calculable Gaussian fluctuation, while the same cylinder contains completions of height (1−o(1))Y(x) by the elementary CRT shift. The typical conditional law and the superlinear maximum coexist in every one of these cylinders.


## Deterministic finite sample

The attached fixed-seed program samples 192 early vectors at each of nine cutoff pairs with x=1,000, 10,000, or 100,000 and α=.4711, .6, or .8. It emits the arithmetic center, number of phases certified by the 2p span test, sample quantiles, mean, and variance of (θF−r)/√r among those certified. Counts with a failed sufficient span test are explicitly excluded; no sample is represented as a proof of a distributional law. At x=100,000 all 576 sampled heights were certified; across the three α values the empirical normalized variances were .339, .377, and .359. The asymptotic variance in the macroscopic normalization is 1−exp(−γ)≈.43854, and no finite-x error rate is inferred from these data.

[Montgomery–Soundararajan, equations (11), (15) and Theorem 1](https://doi.org/10.1007/s00220-004-1222-4) · [Gorodetsky, Lemma 1.5, Theorem 1.3 and (1.12)](https://doi.org/10.1007/s00209-024-03601-w) · [Montgomery–Vaughan, even moments](https://doi.org/10.2307/1971274) · [bibliography and statement of Hooley's earlier reduced-residue spacing laws](https://doi.org/10.1017/S0013091501000724). The original growth order of the global primorial maximum Y(x) remains open.
