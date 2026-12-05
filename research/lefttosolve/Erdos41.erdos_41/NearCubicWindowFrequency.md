# How often can a B₃ enumeration follow a cubic on a dyadic window?

For a strictly increasing integer B₃ enumeration f(1),f(2),..., write

    E(N) = max_{N/2≤n≤N} |f(n)−αn³|,

where α>0 is fixed and N runs over powers of two. The proof is finite, so it also applies to finite initial segments up to their last available rank.

- For each fixed ε>0 and C≥0, the number of dyadic N≤X with E(N)≤C N^(3−ε) is O_(α,C,ε)(1+log log(X+3)).
- Along any set of dyadic ranks with E(N)=o(N³), the proportion of good ranks among 1,2,4,...,2^j tends to zero as j→∞.
- The first upper bound has the correct order when 0<ε≤1: there exist fixed α,C and one infinite B₃ enumeration for which at least (log log X)/(log 3)−O(1) dyadic N≤X satisfy E(N)≤C N².

There is no global cubic growth or density assumption on f. Existing signed-packing arguments already exclude globally regular B₃ sequences and force oscillation on windows of a fixed sufficiently large multiplicative width. Here the dyadic windows themselves need not be adjacent, and a matching construction shows the order of possible recurrence at quadratic error.

## One window occupies many signed integer values at every intermediate scale

Take a dyadic N≥16, and let H≥1 be real with

    max(24αN²,4E(N),1) ≤ H ≤ αN³/4.                        (1)

Use the integer ranks N/2≤i≤9N/16, 5N/8≤j≤11N/16. Their ranges are disjoint and have at least N/16 choices each. Set z₀=(i³+j³)^(1/3) and h=H/(12αN²). Every integer k in [z₀,z₀+h] satisfies j<k<N: the minimum z₀/N exceeds 11/16, the maximum is less than 0.81, and h≤N/48. The interval has at least h/2 choices since h≥2. The identity for the difference of two cubes gives 0≤α(k³−i³−j³)≤3αN² h≤H/4. The three approximation errors then give

    |f(i)+f(j)−f(k)| ≤ H/4+3E(N) ≤ H.

There are at least H/(6144α) ordered triples from this window. For distinct ranks i<j<k, the signed value f(i)+f(j)−f(k) identifies all three ranks: equality with another such expression gives equality of positive three-term multisets after adding both negative entries to the opposite sides. Since f(k) differs from f(i),f(j), it must equal the other negative entry. The positive pair then agrees in increasing order. Across different dyadic N the i-ranges are disjoint. Hence the *same* integer budget [−H,H] bounds the combined triples from all windows for which (1) holds. As that interval contains at most 3H integers, at most 18432α of these windows can cover any fixed H.

## Integrating the bounded overlap

For E(N)≤C N^(3−ε) let σ=max(2,3−ε)<3 and B=max(24α,4C,1). The intervals [B N^σ,αN³/4] are contained in (1) for large N and have uniformly bounded overlap. In coordinates u=log H each interval has integral

    integral du/u = log[log(αN³/4) / log(BN^σ)] → log(3/σ)>0.

All windows N≤X are contained below u=3 log X+O_α(1); discard a fixed finite number so that their lower endpoints in u exceed 1. Integrating the overlap bound with weight du/u proves the asserted O(log log X) estimate. If instead E(N)=o(N³) along a selected family, use the full interval in (1). Its ordinary length in coordinates u=log H tends to infinity along that family. The bounded overlap gives total length O_α(log X). Taking an arbitrarily large lower bound on the individual lengths beyond a fixed cutoff proves that the selected family has o(log X) members up to X.

## Variable coefficients and a positive fraction of exceptional ranks

Independently in each dyadic window allow its own coefficient α_N∈[a,D], with 0<a≤D fixed, and allow up to N/4096 exceptional ranks in [N/2,N] on which the error is arbitrary. Let E_N be an upper bound for |f(n)−α_N n³| on the remaining ranks. The same O_(a,D,C,ε)(log log X) conclusion holds for E_N≤C N^(3−ε), and the same zero dyadic density conclusion holds for E_N=o(N³).

To check robustness, use the same i,j,k and h with α replaced by α_N. Before deleting exceptions there are at least N²h/512 admissible triples. A fixed i or j occurs at most 2Nh times, as h≥2. A fixed k occurs at most 4Nh times: for each i the possible j³ lie in an interval of length at most 3N²h between (k−h)³−i³ and k³−i³. On the allowed j-range the derivative of j³ exceeds N², giving at most 3h+1≤4h integers j. The i,j,k ranges are pairwise disjoint. Deleting N/4096 ranks therefore leaves at least N²h/1024 triples. For the survivors the previous estimate still applies, giving H/(12288D) distinct integers per window. The common interval of H,

    max(24D N²,4E_N,1) ≤ H ≤ aN³/4,

therefore has overlap at most 36864D. The same integrals finish the two conclusions. At any fixed 0<δ<a/16, the upper dyadic density of windows with E_N≤δN³ is at most

    min(1, (3 log 2)·36864D / log(a/(16δ))).

Indeed [4δN³,aN³/4] is contained in the allowable interval for all sufficiently large N. Its length in coordinates log H is log(a/(16δ)). Use the unweighted overlap integral and divide by the total number of dyadic windows up to X.

The fixed-δ bound holds for **upper Banach density in the dyadic exponent**, not only upper asymptotic density. Indeed for N=2^j with J≤j<J+K, all intervals [4δN³,aN³/4] in log H lie in a common interval of length at most 3K log 2+log(a/(16δ)). Therefore their number is at most

    36864D · (1 + 3K log 2 / log(a/(16δ)))

uniformly in every sufficiently large starting exponent J. Taking K large and then δ small proves zero upper Banach density whenever E_N=o(N³) along the selected windows. The power-saving version also gives uniform local lacunarity: for every 1<c<3/σ and large Y, at most 36864D good dyadic ranks belong to [Y,Y^c], because all their H-intervals contain a common point once B Y^(cσ)≤aY³/4.

In particular this applies to a putative counterexample to Erdős 41. Its one-based enumeration f satisfies an eventual upper bound f(n)≤D₀n³, and has an eventual lower bound f(n)≥n³/20 by packing the binomial(n+2,3) distinct triple sums from its first n entries into [3f(1),3f(n)]. Hence any coefficient achieving even relative accuracy δN³ at all but N/4096 ranks is bounded above and below on all sufficiently large windows for sufficiently small absolute δ: evaluate at any nonexceptional n∈[N/2,N] and use N³/n³≤8. For instance [1/40,D₀+1] works if δ≤1/320. The theorem now applies to the best freely selected coefficient on each window. Fixing δ so that the last displayed upper density bound is less than 1/2 shows that a positive lower density of dyadic scales have **more than N/4096 macroscopic deviations from every local cubic coefficient**. The sign of each deviation may differ; no monotonicity of the normalized enumeration is assumed. This leaves sequences with rough behavior on such windows available to H2.

## Uniformly Lipschitz profiles with additive growth

The same packing gives a profile-independent test. Fix b,g,L>0. On a good dyadic scale assume a continuous nondecreasing function F_N on [1/2,1] satisfies F_N(1/2)≥b, F_N(1)−2F_N(1/2)≥g and Lipschitz constant ≤L, and that

    |f(n)−N³ F_N(n/N)| ≤ E_N       for N/2≤n≤N.

No relationship between the functions on different scales is required. The same O(log log X) upper bound holds on windows with E_N≤C N^(3−ε) and zero upper Banach density holds when E_N=o(N³). The constants now depend on b,g,L,C,ε as appropriate. A lower Lipschitz assumption is unnecessary for uniform error.

Choose r>0 no larger than min(1/40,b/(16L),g/(16L)). Choose independent integer ranks with i/N in [1/2,1/2+r] and j/N in [1/2+2r,1/2+3r]. The target s=F_N(i/N)+F_N(j/N) lies at least b above F_N(j/N) and at least 3g/4 below F_N(1). The intermediate value theorem gives u with F_N(u)=s. The Lipschitz bound gives u≥1/2+b/L and 1−u≥3g/(4L). For

    max(8LN²,4E_N,1) ≤ H ≤ gN³,

let h=H/(4LN²)≥2. All integer k in [Nu,Nu+h] have j<k<N and |N³F_N(k/N)−N³s|≤H/4. Thus they supply at least h/2 witnesses per pair i,j. For all large N there are at least rN/2 choices in each positive range, so each admissible window supplies at least r²H/(32L) distinct integer signed values in [−H,H]. The i-ranges separate different dyadic windows. Common capacity therefore bounds the overlap by 96L/r², and the previous integrals apply.

If in addition F_N(v)−F_N(u)≥l(v−u) for v≥u and fixed l>0, the statement survives deletion of up to ηN completely exceptional ranks for some η(b,g,L,l)>0. For a fixed k and i, the possible j-values satisfy F_N(j/N)∈[F_N(k/N)−F_N(i/N)−Lh/N,F_N(k/N)−F_N(i/N)]. Their number is at most (L/l)h+1. Each i or j occurs in at most 2Nh witnesses, and the three role ranges are separate. This bounds each deleted rank's losses by max(2,1+L/l)Nh, whereas the original number of witnesses is at least r²N²h/8. Taking η≤r²/(16 max(2,1+L/l)) retains half the witnesses.

## Consequence for actual steep intervals in a cubic-bounded enumeration

Assume eventually a₀n³≤f(n)≤D₀n³ with a₀,D₀>0. The scales satisfying f(N)/f(N/2)≥4 have positive lower Banach density in the dyadic exponent. To see this, over any consecutive K sufficiently late dyadic steps, the sum of the log ratios is at least 3K log 2−log(D₀/a₀). A single ratio is at most 8D₀/a₀. If all but J ratios are below 4, the sum is at most K log 4+J log(8D₀/a₀). Thus a positive fraction are at least 4 uniformly over long bands. On those growth scales f(N)−2f(N/2)≥(a₀/4)N³ and f(N/2)≥(a₀/8)N³.

Fix any L>0. There are δ=δ(a₀,D₀,L)>0 and d=d(a₀,D₀)>0 such that a family of dyadic exponents of lower Banach density at least d admits two actual ranks N/2≤i<j≤N with

    f(j)−f(i) > L N² (j−i) + δ N³.

Indeed, on a growth scale where every pair obeys the reverse weak inequality, write h_n=f(n)/N³ and use the envelope

    F_N(x)=min_{N/2≤n≤N} [h_n+L max(x−n/N,0)].

It is nondecreasing and L-Lipschitz. At every sampled k, h_k−δ≤F_N(k/N)≤h_k: earlier n use the pair inequality and later n use monotonicity. The endpoint conditions above supply uniform b=a₀/16,g=a₀/8 if δ is small enough. The fixed-δ bounded-overlap estimate for these Lipschitz profiles has upper Banach density O_(b,g,L)(1/log(g/(4δ))). Choose δ sufficiently small compared with the positive lower Banach density of growth scales. Subtracting gives the asserted positive lower Banach density of actual steep intervals. This restricts an unrestricted H2 candidate without assuming convergence, differentiability, or a polynomial law.

## Quadratic-error construction giving the matching order

Use the folded construction in [NearCubicSubsequenceWindows.md](NearCubicSubsequenceWindows.md), with θ=1/2 and α=2²⁴. One may prescribe the dyadic rank N first and choose a prime p∈[16N,32N] by Bertrand's postulate. The smallest slope in the proof is now at least αθ²/(144·32²)>8, while N/p≤1/16 and y(N)/p≤α/(144·16³). Thus the same fixed integer bin width and the same matching proof give E(N)≤C N² for an absolute C, as long as p>2M for the largest old value M and N/2 exceeds the number of old ranks.

Starting from any sufficiently large first such window, take the next N to be the smallest power of two at least M+1, where M=f(N_old). By the previous quadratic approximation M=α N_old³+O(N_old²), so N/2 exceeds the previous length. The prime p≥16N now meets the prefix constraint. Inductively the successive accepted dyadic ranks satisfy

    log N_(j+1) = 3 log N_j + O(1),
    log log N_j = j log 3 + O(1).

The second assertion follows since the first term is sufficiently large and M is bounded above and below by positive constants times N_old³. Every sufficiently large X lies between consecutive such ranks. This proves the displayed lower count. This sequence has unbounded normalized values between its designated windows and does not have positive lower cubic density.

The signed-triple injection is [SignedPacking.lean](SignedPacking.lean). For the prior regular-case theorem and its sources see [upstream pull request 20770](https://github.com/lefttosolve2/open-math-agents/pull/20770).
