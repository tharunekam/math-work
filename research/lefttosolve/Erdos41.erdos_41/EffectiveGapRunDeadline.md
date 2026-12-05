# Explicit growth when the gap direction changes only logarithmically often

For a finite centered integer B₃ row 0=a₁<⋯<a_k put D=max_(i≤k) a_i/i³. Suppose its successive gaps can be partitioned into R consecutive runs. In each run assume that either every earlier gap is at most Q times every later one, or every later gap is at most Q times every earlier one, where Q≥1. Write log_* x for the number of binary logarithms needed to reach a number at most two, with value zero below two. There is an absolute constant C such that for k≥4,

    log_* k ≤ C (1+D)² Q² (1+R/log k)^4.

Consequently R≤A log k forces D+1 ≥ c sqrt(log_* k)/(Q(1+A)²). At fixed D,Q one needs at least c(D,Q) (log k)(log_* k)^(1/4) runs for all sufficiently large k. The result is uniform over individual finite rows. For much smaller run counts, FiniteGapTurningPoints.md gives a faster logarithmic deadline lower bound. Both estimates follow from one-dimensional B₃ counting and have different quantitative ranges.

## A fixed fraction of separated endpoints

Let J=floor(log₂ k), and consider the K consecutive complete rank shells m=2^j with floor(J/2)+1≤j≤J. Thus K is comparable to log k and the minimum j is at least K−1. Intersect the runs with these disjoint gap shells. The sum of their local run counts is at most R+K. At least K/2 shells therefore have at most L=ceil(2+2R/K) local runs.

On one such shell, runs with length less than m/(8L) account for at most m/8 of its m/2 gaps. The other runs cover at least 3m/8 ranks. We can assume m/(8L)≥4 throughout the band: otherwise L≥c 2^(J/2) and the displayed claim follows immediately for large J. A consecutive block of n≥2 B₃ values spans at least n³/18, by counting all its unordered triple sums.

For a Q-quasi-increasing run of length l≥4, its first floor(l/2) gaps span at least floor(l/2)³/18. Every gap in the second half is at least their mean divided by Q. For a Q-quasi-decreasing run, apply the same reasoning from the last half to the first half. Thus at least l/3 gaps in each retained run are ≥c l²/Q. In aggregate, at least m/8 gaps satisfy

    g_i ≥ c m²/(QL²)

after adjusting c downwards. This summed argument keeps the selected rank fraction independent of L. Take σ=1/16 to allow harmless rounding and use actual left endpoints of the gaps. Their normalized spacing is ≥c/(mQL²), so their 1/m-normalized histogram height at each bin width w≥1/m is at most 1+CQL². The endpoint values a_i≤Dm³ give the support cutoff; a translation of a zero-based row by one to use the positive-integer convention only raises it to D+1. At least a fixed fraction p=1/3 of the K scales are therefore histogram contacts through all levels up to their exponent.

## Inverting the finite count

Use the explicit parameters from EffectiveSparseContacts.md with σ=1/16, p=1/3, support D+1 and B=1+CQL². In its notation

    e=σ²/(D+3),   τ=e²/(64B),   M=2+ceil(B/τ),   q=50/(p c_*),

where c_*=σe/2. Hence M≤C(1+D)²Q²L⁴ and q≤C(1+D). The initial scale shift c₁ may be chosen ≤C log(2+D) and c₂ is absolute. If c₁>sqrt(K)/20 then (1+D)² already dominates log_* k, so take c₁≤sqrt(K)/20. For large K the histogram depth H=floor(sqrt(K)/10) is below every band exponent and the predecessor constraint t(H)(t(H)+1)/2≤pK/4 holds, since t(H)=ceil(H/3)+c₁. The finite contact conclusion yields H+1≤b_M(q).

To track its size, the recurrence uses u(l)=t(l)+ceil(16(t(l)+1)^3/p), so u(l)≤C(l+c₁+2)^3. With a sufficiently large absolute C let x₀=C(2+D+q+c₁). For every l≥0 the next iterate in that recurrence plus x₀ is bounded by 2^(2^(l+x₀)): the additive terms l+3u(l)+c₂+1 and the term ceil(q 2^u(l)) are dominated by this expression. It follows inductively that log_*(b_M(q)+x₀)≤2M+log_*x₀+O(1). Since H≈sqrt(K) and k≤2^(3K) for large K, the bound H+1≤b_M(q) gives log_*k≤2M+log_*x₀+O(1). Absorbing the last term and small-K cases proves the stated estimate.
