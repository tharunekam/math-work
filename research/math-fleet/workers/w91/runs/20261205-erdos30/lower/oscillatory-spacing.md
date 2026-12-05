# An oscillatory CDF estimate for cyclic Sidon spacings

Let a cyclic Sidon set have k marks modulo M and largest clockwise spacing G, including its occupied endpoint. If M ≤ k² and M/k ≥ 1,000,000, then

    5000 k G > 7501 M.

The same inequality holds for every cyclic Singer perfect difference set of order r ≥ 2 and every cyclic Bose relative difference set of order q ≥ 3, including all small orders. Removing the interior of the largest gap gives k integer Sidon marks in at most M − ⌊7501M/(5000k)⌋ sites. For a real sequence of mean spacing one with Poisson pair correlations as in Altman–Chase, the corresponding conclusion is limsup(λₙ₊₁−λₙ) > 3/2 + 1/5000. These spacing estimates concern the existing construction and do not settle the all-integer Erdős 30 error estimate.

The finite-lag setup, gap expectation estimates and positive Gram test come from [the earlier ten-point argument](singer-finite-ten-lag.md). The refinement below integrates the Fourier derivative against the monotone part of the cumulative distribution and estimates two lower-tail costs simultaneously.

## Lag measures

Assume all k normalized gaps Xᵢ are at most 3/2+δ, where δ=1/5000. Choose the initial mark uniformly, so that E Xᵢ=1 and the gap process is stationary. For 1 ≤ s ≤ 9 put Sₛ=X₁+⋯+Xₛ and Yₛ=Sₛ+U, where U is independent uniform noise on [−η,η], η=k/(2M) ≤ H=1/2000000. Let μₛ be the law of Yₛ. Directed differences are distinct residues, so νⱼ=μ₁+⋯+μⱼ has density at most M/k² ≤ 1. Each Yₛ≥0 and E Yₛ=s. For the real-sequence limit use H as the same numerical upper bound and take U=0.

Set λⱼ to Lebesgue measure on [1/2,j+1/2], so it has the same mass and first moment as νⱼ. Put Dⱼ=Fνⱼ−Fλⱼ. This integrable function is nonincreasing on [1/2,j+1/2], nonpositive above j+1/2 and has integral zero. Write D₊=max(D,0), D₋=max(−D,0).

Set e=δ+H, a=1/2+e, c=59/100. The unit-density probability P on [a,a+1] stochastically dominates μ₁: the density of μ₁ is at most one and Y₁≤a+1. Thus d=Fμ₁−F_P≥0, its integral equals e, and d is nonincreasing on [a,a+1]. Let α=E(1/2−Y₁)₊. Integration up to 1/2 gives 0≤α≤e. Monotonicity then gives d(c)≤(e−α)/(c−a). As F_P(c)−Fλ₁(c)=−e, put p=(e−α)/(c−a)−e. For every j≥2,

    ∫_{−∞}^c (Dⱼ)₊ ≤ e + Σ_{s=2}^j E(c−Yₛ)₊,
    (Dⱼ(c))₊ ≤ max(0, p + Σ_{s=2}^j Pr(Yₛ≤c)).

The first inequality follows from F_P≤Fλ₁, ∫d=e, and ∫_{−∞}^c Fμₛ=E(c−Yₛ)₊. On this interval Fλⱼ=Fλ₁.

## The oscillatory bound

Let t=8π/3, f(x)=exp(itx), b=j+1/2−c and K=b+1/4. The coefficient difference Δⱼ=∫f d(νⱼ−λⱼ) equals −∫f′Dⱼ dx. On [c,j+1/2], all positive superlevel sets of (Dⱼ)₊ are intervals beginning at c, up to endpoints. For any such interval [c,u], |∫f′|=|f(u)−f(c)|≤2. Integrating those inequalities in the level yields

    |∫_c^{j+1/2} f′(Dⱼ)₊ dx| ≤ 2 (Dⱼ(c))₊.

Put L=∫_{−∞}^c(Dⱼ)₊ and P₀=(Dⱼ(c))₊. The full negative area equals the full positive area and is at most L+b P₀. The positive area below c contributes at most tL to |Δⱼ|. The oscillatory estimate bounds the remaining positive contribution by 2P₀. Since t>8, this proves |Δⱼ|/t ≤ 2L+K P₀. For j=1 use |Δ₁|/t ≤ 2e, since F_P≤Fλ₁ and D₁ has integral zero.

For Aₛ=s/2−H>c, Jensen's inequality gives E(1/2−Xᵢ)₊≤α, and Yₛ≥Sₛ−H gives E(Aₛ−Yₛ)₊≤sα. For every y≥0,

    2(c−y)₊ + K·1[y≤c] ≤ max((2c+K)/Aₛ, K/(Aₛ−c))·(Aₛ−y)₊.

Indeed, on [0,c] the ratio is fractional linear and hence extremal at 0 or c. For y>c the left side vanishes. Consequently, for j≥2 the following affine upper bound holds for |Δⱼ|/t:

    Bⱼ(α)=2e + K p + α Σ_{s=2}^j s max((2c+K)/Aₛ, K/(Aₛ−c)).

If p+Σ Pr(Yₛ≤c) is negative, the term K P₀ drops out. The resulting bound 2e+α Σ 2cs/Aₛ is also ≤Bⱼ(α): the difference is at least K(p+α Σ s/Aₛ), nonnegative at both α=0 and α=e and therefore on the full interval. For the first endpoint c−a<1; for the second j≥2 and 2/A₂>1. Put B₁(α)=2e.

## Gram certificate and finite orders

Use weights w=(2,5,7,8,9,9,8,7,5,2), autocorrelations Aⱼ=Σᵢ wᵢwᵢ₊ⱼ, and A₁₀=0. The nonnegative squared Fourier sum for ten centered partial sums forces

    0 ≤ A₀ − (2√3/t) Σ_{j=1}^9 Aⱼ
        + 2t Σ_{j=1}^9 √(Aⱼ²+AⱼAⱼ₊₁+Aⱼ₊₁²) Bⱼ(α).

This is the earlier centered Gram calculation with the sharper individual |Δⱼ| bound. Smoothing multiplies off-diagonal terms by sinc(tη) in [0,1] and preserves nonnegativity. Summation by parts produces the indicated square roots since cos t=−1/2. The uniform comparison lag has centered coefficient −√3/t. The right side is affine in α, and both endpoints are strictly negative under exact rational enclosures t≤176/21, √3>433/250 and upward rounding of the nine square roots. The larger certified upper bound is below −0.2275. [Rational replay](verify_oscillatory_spacing.py) · [Exact output](oscillatory-spacing-replay.json)

For finite orders use the short-difference count in [the uniform Singer–Bose proof](uniform-singer-bose-spacing.md). Put m=⌊n/2⌋ and Q(m)=Σ_{h=1}^m min{u : u(u+1)/2≥h}, where n is the relevant order. The sufficient strict inequalities are 5000Q(m)>n²+n+2501 for Singer and 5000Q(m)>n²−1+2500(n−1) for Bose. For n≥4 the latter dominates the former. Its right side is at most 4m²+5004m. At triangular numbers Tᵤ=u(u+1)/2, three times the margin 5000Q(Tᵤ)−4Tᵤ²−5004Tᵤ equals u(u+1)[u(4997−3u)−5006]. For 2≤u≤1000 the bracket is positive because u(4997−3u)=9982+(u−2)(4991−3u). Between consecutive triangular numbers Q is affine and the quadratic comparison is convex. Since T₁₀₀₀=500500, this covers 3≤m≤500000. At m=2 the margin is 4976. Direct computation gives positive Singer margins at n=2,3. At Bose order 3, the missing residue 4 excludes the only distinct triple of gaps at most four summing to eight, so the largest gap is at least five. The finite range extends through n=1,000,000. For every n≥1,000,001 both M/k≥1,000,000 and M≤k² hold.

For the real-sequence conclusion, the finite-dimensional weak-limit argument in [the Poisson pair-correlation proof](finite-lags-poisson-corollary.md) gives stationary nine-gap laws of mean one with ν₉ dominated by Lebesgue measure if the limsup is at most 3/2+δ. The proof above uses those properties with zero smoothing and gives the same contradiction. The established qualitative context and the earlier quantitative excess are due to [Altman and Chase](https://arxiv.org/abs/2210.17466).
