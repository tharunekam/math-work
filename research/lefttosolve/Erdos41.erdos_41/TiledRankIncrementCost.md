# Cubic displacement in tiled rank intervals

For real ranks, write G(r,t)=(a_floor(r)−a_floor(tr))/r³. Consider a strictly increasing ordinary B₃ row with a_i≤Di³, and sample r by dr/r over any interval whose logarithmic width tends to infinity. The same argument works for sequences of finite rows under these caps through the largest sampled rank. Fix t₀,c,p∈(0,1). If the event G(r,t₀)≤cD has upper frequency at least p, then

    sqrt(6D)−I ≥ ∫_(t₀)^1 W(t) F_p(min(1,c/(1−t^(3L(t))))) dt,
    L(t)=floor(log(t₀)/log(t)).

The weights W, normalizer I and conditional Jensen function F_p are given explicitly in [IncrementJensen.md](IncrementJensen.md).

**The finite telescoping step.** For t₀≤t<1 choose L=L(t) and select j in {0,…,L−1} with probabilities t^(3j)/A, A=Σ_j t^(3j). Conditional on an outer rank r, the mean of Z_j=G(t^j r,t)/(D(1−t³)) is precisely

    [a_floor(r)−a_floor(t^L r)]/[D(1−t^(3L))r³].

Since t^L≥t₀, on the short-span event this mean is at most c/(1−t^(3L)). The floor convention preserves the telescoping identity at every finite r.

**Moving averages.** Select a subsequence of rank windows with bad frequency tending to a limit at least p. Along it, sample t independently as in the difference-energy argument. Each of the rank shifts s=t^j lies in [t₀,1], so for a bounded test of the increment law at fixed t, replacing r by sr changes its mean by at most 2‖test‖∞ |log t₀|/log(V/U), uniformly even when L is large. The mixture over j therefore has the same limiting (t,Z) law as the unshifted increment. On compact t intervals away from 1 these variables are bounded, so the conditional means may also be passed to a joint limit together with the outer event's indicator. The event remains independent of t with limiting mass at least p. The exceptional breakpoints of L are countable. One may equivalently truncate t to lie below 1−η and work on each of the finitely many constant-L intervals before sending η to zero. Discard a vanishing initial rank segment to handle sr<1.

The unconditional mean of the normalized Z at fixed t is at most one, as in the difference-energy theorem. After trimming the limiting outer event to mass p by independent randomization, the mean within that event satisfies the finite bound above. Thus the conditional cost is ≥1+F_p(c/(1−t^(3L))) when that argument is less than one, and ≥1 throughout. Integrating against the [signed difference energy budget](WeightedRankIncrementCost.md) proves the inequality.

**Coefficient two.** Every D=2 row satisfies the following strict upper logarithmic frequencies, including on moving rank windows as above.

| Tested last fraction | Span at most | Upper frequency |
| --- | --- | --- |
| Half | r³/10 | 0.164 |
| Quarter | r³/50 | 0.116 |
| Tenth | r³/500 | 0.079 |

For any twelve fixed positive dilations s_j, all twelve last-tenth increments simultaneously exceed (s_j r)³/500 on a lower logarithmic frequency strictly above 0.052. Use the union bound after the twelve bounded log-rank shifts. Choosing s_j=(9/10)^(j−1) gives twelve consecutive rank intervals on which every individual span exceeds twice the cube of its real rank width.

**Exact scalar check.** The [integer implementation](verify_tiled_increment_cost.js) rounds down the transformed W measure on 2,048 equal bins in the same variable x used in the companion proofs. For t in a bin [l,r] contained in [t₀,1] and any 1≤h≤8 with l^h≥t₀, one has 1−t^(3L)≥1−r^(3h). One also has t^(L+1)≤t₀, hence 1−t^(3L)≥1−(t₀/l)³. The implementation takes the largest of these rational lower bounds. As F_p is decreasing up to one, this supplies a valid pointwise lower bound on each bin. Both radicals in F_p are rounded down independently. The [receipt](receipts/tiled-increment-cost.json) records three positive integer margins. This arithmetic check does not assert formal verification of the analytic moving-rank theorem.
