# A sharpened splice and finite corridor estimates

This supplements DUAL_INDUCTION.md. It improves the conditional finite startup, without establishing the outstanding startup tables.

## Integer rounding within one term

Let m⁺_θ(d) price all signed digits, including +θ for the terminal carry. Each path price remains affine with slope P−N, now counting the actual terminal. For d>0 the endpoint θ=0 cannot maximize because m⁺_0=0 and m⁺_(1/2)>0. If θ=1 maximizes, then its left derivative is nonnegative and is the maximum slope of all paths optimal there. Also the terminal representation d=2^l−(2^l−d) has one positive and at least one negative and is θ=1-optimal. Thus at every maximizer, including this endpoint, optimal paths A,D with opposite weak imbalances exist.

For j from zero to l take the corrected splice from DUAL_INDUCTION.md. Its signed imbalance including its corrections is
I(j)=Σ_(i<j) δ_i^A + Σ_(i≥j) δ_i^D + c_j^A−c_j^D+c_l^D.
An exact cancellation gives I(j+1)−I(j)=−(c_(j+1)^A−c_(j+1)^D). It changes by at most one and takes opposite weak signs at the endpoints. For some j it equals zero.

For the two high subpaths with their common original terminal pricing, the suffix minimum difference Δ=V_1−V_0 still lies between −(1−θ) and θ. This holds at the terminal itself and is preserved by the digit recurrences. If c_j^A=0 and c_j^D=1, the splice correction contributes one negative and the net excess cost is Δ+(1−θ)≤1. In the reverse case it is −Δ+θ≤1. Equal carries cost nothing extra. Since the terminal cost was included all along, the price of the whole corrected splice is ≤m⁺_θ(d)+1. At I(j)=0 its two sign counts each equal that price. Normalizing incurs no increase, and high coefficients can be replaced by at most one positive 2^l as in DUAL_INDUCTION.md. Thus the balanced radius is ≤max_θ m⁺_θ(d)+1.

The exact 14 parameter intervals from check_dual_pressure.py can control maxima without a length-dependent parameter grid. A path including its terminal coin has at most l+1 terms, so its price changes by at most (l+1) times the parameter change. The old common matrix certificate pays for l steps, leaving one extra interval-radius factor. At midpoint θ=p/d₀≤1/2 the new pressure starts with terminal costs (0,θ) and initial Δ=p. For the reflected upper half, complementing bits and carries gives incoming carry one, terminal costs (1−θ,0), and initial Δ=−(d₀−p). Its additional initial cost plus final Δ/d₀ is i/d₀, where i indexes the final matrix state in ascending order. Summing the rigorous constants of the direct and reflected endpoints on all fourteen intervals costs <2^13, as verified by check_sharp_splice.py. Hence
bad(l,h) ≤ 2^25 (237/20)^l 2^(−12h).
This is an upper bound allowing integer rounding down.

## Edge-aligned dyadic bin histogram

At a normalized center −x, W=2^w sites can be covered in exactly as many ways as residual values in [x,x+W−1]. Take bins x=jD,...,(j+1)D−1 with D=2^l and w≤l<s. A residual may use at most m=h−1 powers through 2^s. For a fixed high quotient the remaining low bits form an initial Hamming ball. As x slides across one W-block, the count is monotone: in each step a given low-bit pattern is replaced by the same pattern of the next high quotient. The two balls are nested. Within a D-bin the largest allowed ball is achieved at either high endpoint j or j+1, since intermediate W-block quotients have every set bit of j together with nonnegative low-bit weight.

Write n=s−l and k(j)=floor(j/2^n)+popcount(j mod 2^n) for j≥0. The safe bin upper weight is V(w,m−min(k(j),k(j+1))) where V(w,t)=Σ_(0≤i≤t)binom(w,i), with V=0 for t<0. The edge j=−1 has cost zero. For each fixed block index b=floor(j/2^n), classify adjacent pairs by the number of trailing ones of j mod 2^n. At t<n, let x count the higher ones beyond the first 0. The minimum cost is b+x+min(t,1). The counts at t=0 are binom(n−1,x). At t=1,...,n−1 the sum with that x is binom(n−1,x+1). At the block's last j the adjacent cost minimum is b+1. Summing all blocks b≥0 together with the left edge gives the upper histogram
weight V(w,m−c) with multiplicity 2 V(s−l−1,c),   c=0,...,m.
The right endpoint can be unattained and this formula is then an upper bound. The origin matters: nontrivial fractional D-bin shifts require fresh bounds. finite_bins.py implements this formula and the integer quadratic penalty dual under the assumption that there are at most two real coin pairs per permitted difference.

## Conditional startup reduced to 2,000

Assume all h<2000 corridors for s≥3h+1 hold with room rB, r≥3/64. For h≥2000 and α≤7/64 use the archived sparse cone. For 7/64≤α≤1/6 set R=237/20, r₀=3.567 and l=floor((s+12h−25)/(1+r₀)). Then l≤s−2h and the preceding pressure estimate gives bad(l,h)≤2^(s−l). With T≤4·2^(s−l) the ambient-bin bound of DUAL_INDUCTION.md now gives C≤8·2^(s−l).

Here M≤2^(sH(α))/sqrt(s). To see this, set v=h/(s−h+1)≤1/5. In M=Σ_(i<h)(h−i)binom(s,i), successive binomial ratios below h are at most v, so M≤[v/(1−v)^2]binom(s,h)≤(5/16)binom(s,h). For completeness, the Fourier coefficient estimate on a Bernoulli(α) sum gives
binom(s,h)α^h(1−α)^(s−h) ≤ (1/π)∫₀^π exp(−2sα(1−α)t²/π²) dt ≤ sqrt(π)/(2sqrt(2sα(1−α))).
It uses sin(t/2)≥t/π and 1−x≤e^(−x). On [7/64,1/6] the resulting constant times 5/16 is strictly below one, using π<4.

The exact entropy inequality of check_induction_rates.py remains valid with the rational r₀, giving 1+12α−(1+r₀)H>.010. Since .010/(1+r₀)>1/460 and 25/(1+r₀)<6, the aligned capacity divided by 2^s satisfies
MC/2^s ≤ (1024/sqrt(s)) 2^(−s/460).
Choosing floor(MC)+1 sites costs at most one additional grid step. Here l≤2s/3 and h≤s/6. The mask height/room and fractional travel additions together fit a total stage bound (1028/sqrt(s))2^(−s/460) for s≥12000. Since s≥6h in this regime, summing by blocks of 460 in s and 77 in h bounds the double sum over h≥2000 by
(1028/sqrt(12000))·920·154·2^(−12000/460) < .019.

For 1/6≤α≤1/3 choose l=floor(min((512/130)(h−4),.95s)). Now s−l≥.05s≥300, so the 512-block prefix bound from DUAL_INDUCTION.md applies (including the terminal partial-block bound). By H(α)/α decreasing and H(1/3)<.919, one has l−sH(α)≥.037h−17. At this stage there are no bad differences. With M≤(s+1)2^(sH), the charge is at most
4(s+1)2^(17−.037h)+2^(1−.05s)+2^(h−s)+2^(−s).
There are at most 6h possible dimensions here, with 3h≤s≤6h. For h≥2000 the sum over all such pairs is <.001, as may be verified by grouping h into blocks of 100. In block h=2000+100k,...,2099+100k, the largest index is below 2100(k+1), whereas the factors of 2^(−.037h) fall by at least 2^3 each block. Applying Σ_(k≥0)(k+1)^2/8^k = 576/343 bounds the leading term by
100·6·2100·4·(6·2100+1)·2^(17−74)·576/343 < .000001.
The smaller exponential terms fit within the claimed .001.

Thus a uniform base r≤.98 through height 1,999 suffices for the large-height induction, using its original dimension assumptions. The finite base and the first-offset prefix bridge remain separate mathematical obligations.
