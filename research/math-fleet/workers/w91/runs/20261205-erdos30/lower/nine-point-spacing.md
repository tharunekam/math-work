# A fully finite large-spacing bound for cyclic Sidon sets

Let A have k marks on a cycle of M integer sites. Suppose distinct ordered pairs of distinct marks have different directed differences modulo M. Put a=M/k. If M≤k² and a≥10,000,000, some consecutive spacing exceeds

    (3/2 + 1/2,000,000) a.

The conclusion concerns each individual set. For a Singer set, k=r+1, M=r²+r+1, a=r+1/(r+1). Accordingly, for every prime power r≥10,000,000, one can fit r+1 integer Sidon marks in M−⌊(3/2+1/2,000,000)a⌋ sites. This follows by removing the G−1 unoccupied sites of a longest spacing G. The hypotheses also cover a Bose ruler with M=q²−1 and k=q when a≥10,000,000.

Large gaps above 3/2 have an established history for Poisson pair correlations. Altman and Chase give an infinite-sequence theorem with numerical excess 10⁻⁹. Our argument below uses the finite distinct-difference hypothesis and gives an explicit size threshold. [Altman and Chase, Combinatorics, Probability and Computing 34 (2025)](https://doi.org/10.1017/S0963548324000361)

## The laws of sums of adjacent spacings

Select a mark uniformly and read the normalized consecutive spacings X₁,X₂,… clockwise, dividing each positive integer spacing by a. Let S_j=X₁+⋯+X_j. Each E[X_i]=1 by rotation of the starting index, so E[S_j]=j. The assumptions imply k≥10,000,000, and only j=1,…,8 will be used. The k possible values of each aS_j are distinct positive integers below M. These integers are also distinct between different lags, by the directed difference hypothesis.

Let U be independent uniform noise on [−η,η] with η=1/(2a). Write μ_j for the law of Y_j=S_j+U. The supports contributed by distinct integer distances have disjoint interiors after smoothing, and each atom originally has weight 1/k. Thus the sum of the first eight measures has density at most a/k=M/k²≤1. All individual measures and partial sums have this same density bound. Every Y_j is positive and its expectation is j.

Suppose every spacing is at most (3/2+δ)a, where δ=1/2,000,000. Write e=δ+η and z=1/2+e, so Y₁≤z+1. Among mass-one measures bounded in density by 1 and supported below z+1, the uniform measure on [z,z+1] is rightmost in stochastic order. Its mean exceeds the mean of Y₁ by e. Equivalently, its mean advantage equals the cost of the mass missing above z and the incoming mass below z, each measured by its distance from z. If the amount below z is m, these two costs are each at least m²/2, by packing density 1 immediately next to z. In particular

    P(Y₁≤1/2) ≤ √e,          E[(1/2−Y₁)₊] ≤ e.

The one-dimensional Wasserstein-1 distance from μ₁ to uniform [z,z+1] equals the mean advantage e by stochastic order. Translating that uniform law back by e therefore bounds the distance to uniform [1/2,3/2] by 2e.

For s≥2, Y_s<1/2 implies X₁+X₂<1/2+η. Some X_i for i=1 or 2 is then less than 1/4+η/2. Its value after adding U is less than 1/4+3η/2. As 1/4−3η/2>1/5, the preceding positive-part bound and stationarity give P(Y_s<1/2)≤10e. With the same U, Y_s≥Y₁ pointwise, so E[(1/2−Y_s)₊]≤e for all s.

## Comparison of the cumulative distributions

For 1≤j≤8, compare ν_j=Σ_{s≤j} μ_s with Lebesgue measure λ_j restricted to [1/2,j+1/2]. Both have mass j and first moment j(j+1)/2. For measures of equal mass on the line, the integral of the absolute difference of their cumulative distribution functions is their Wasserstein-1 distance (with the measures unnormalized). Here the signed area is zero because the first moments agree. Hence the absolute area is twice the positive area.

Below 1/2 that positive area is the sum of E[(1/2−Y_s)₊], bounded by je. Throughout [1/2,j+1/2] the cumulative difference is nonincreasing, since ν_j has density at most 1. At the left endpoint it is at most √e+10(j−1)e. Past the right endpoint the difference is nonpositive. Thus the distance is at most W_j, with

    W₀=0,     W₁=2e,     W_j=2j(√e+(10j−9)e) for j≥2.

Only the elementary distance inequality for a Lipschitz test function is needed here. It follows directly by integration by parts against the cumulative difference. Subtracting successive cumulative measures compares μ_j with uniform [j−1/2,j+1/2], with test-function error at most the Lipschitz constant times W_j+W_{j−1}.

## A nonnegative squared norm

Set t=3π. The integral of cos(t(x−j)) for uniform x on [j−1/2,j+1/2] is −2/t. Removing the smoothing changes its expectation by at most tη, since the cosine test is t-Lipschitz. Consequently

    E cos(t(S_j−j)) ≤ −2/t + t(W_j+W_{j−1}+η).

Define S₀=0 and take nine phase points exp(it(S_i−i)) for 0≤i≤8. Their sum has nonnegative squared absolute value for each starting mark. Its expected square is 9+2Σ_{j=1}^8(9−j)E cos(t(S_j−j)), by expanding and rotating the starting mark of each lag. Combining the inequalities would give

    0 ≤ 9−144/t + 2t Σ_{j=1}^8(9−j)(W_j+W_{j−1}+η).

Use t<66/7, η≤1/20,000,000, e≤11/20,000,000 and √e≤3/4000. The right side is bounded above by −75,370,467/96,250,000. Each substitution increases the upper bound. This contradiction proves the stated finite inequality. [Exact rational calculation](verify_phase_energy.py) · [Arithmetic output](phase-energy-replay.json)

The bound improves the interval length along the indicated subsequence of mark counts. The two-sided error estimate at all lengths in Erdős 30 remains open.
