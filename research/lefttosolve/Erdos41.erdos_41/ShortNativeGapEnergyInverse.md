# Sharp short-gap energy and its inverse for diffuse pair-sum weights

Let A be an ordinary integer B₃ set, D=(A−A)∖{0} its signed nonzero site gaps, and p a finite vector on 2A with Σ|p(s)|²=1. Let ρ(s)=|p(s)|² and r(d)=Σ_s p(s+d) conjugate(p(s)). For a positive integer L write

    E(L)=Σ_(d∈D, 0<|d|≤L) |r(d)|²,
    m(L)=sup_x ρ([x,x+10L]).

All sums below are over actual integer labels. Then

    E(L) ≤ 1+15m(L).

Without the diffusion condition the sharp uniform bound for this signed sum is 4 (NativeGapTraceClass.md). Along families with m(L)→0 the sharp bound is 1, and every asymptotic extremizer has the following form: up to o(1) in coefficient ℓ², p is the product u(a)v(b) on pair sums a+b from two disjoint site sets, and is zero on all other pair sums. Here u,v have ℓ² norm one, u is supported in a single interval of diameter L, and ||u||∞→0. Conversely, under m(L)→0 every such product approximation has E(L)→1. The row, pulse, and L may all vary. No assumptions on density or phases are imposed.

There is an explicit intermediate conclusion. If E(L)≥1−η with η≥0, some interval J of diameter at most 5L is incident to at least 1−5η−87m(L) of the pair energy. A pair is incident if at least one endpoint lies in J. At most m(L) of the energy can have both endpoints in this J because their sums lie in 2J.

## Two comparisons in an arbitrary lag mask

For p,q both normalized, draw independent unordered site pairs P,Q according to |p(sum P)|² and |q(sum Q)|². Their endpoints are recovered uniquely by B₂. For any finite mask E of signed lags, count C(P,Q) as the number of (x,y)∈supp(P)×supp(Q) with x−y∈E. Internally repeated endpoints are counted once. If 0∈E, the same-location comparisons are allowed here. Let

    b_p=sup_t ρ_p(t+E+E),    b_q=sup_t ρ_q(t−E−E).

Two distinct comparisons either use both endpoints in both pairs, share a Q-endpoint y, or share a P-endpoint x. Respectively they force sum P−sum Q, sum P−2y, or 2x−sum Q into E+E. The first event has probability ≤min(b_p,b_q) by conditioning in either order. The other two have probabilities ≤2b_p and ≤2b_q by conditioning on the pair supplying the shared endpoint. Since C≤4,

    Pr(C≥2) ≤ min(b_p,b_q)+2b_p+2b_q,
    EC ≤ 1−Pr(C=0)+3 Pr(C≥2).

Set W_p[a,b]=p(a+b) for all a,b∈A and d_p(a)=Σ_b|W_p[a,b]|². The latter is exactly Pr(a∈supp P). The native-gap identity of NativeGapGram.lean gives r_{p,q}(x−y)=(W_p W_q*)[x,y] for x≠y. Therefore |r_{p,q}(x−y)|²≤d_p(x)d_q(y). Summing and using the uniqueness of each nonzero signed gap proves

    Σ_(d∈E∩D)|r_{p,q}(d)|² ≤ EC ≤ 1+3[min(b_p,b_q)+2b_p+2b_q].

This part also covers sparse masks with no interval structure. For p=q and E=[−L,L], each doubled mask has diameter 4L, giving the claimed bound.

## One interval carrying the incident energy

Put m=m(L), θ=η+15m. Under the near-maximum hypothesis the preceding inequalities give Pr(C=0)≤θ for the full interval mask. Fix a pair P₀={a,b}, a≤b, for which a fresh independent pair Q misses both L-neighbourhoods with probability ≤θ. If b−a≤3L, their union lies in an interval of diameter ≤5L and the claim follows.

Otherwise consider X, the event that a fresh pair meets [a−L,a+L], and Y defined at b. Write x=Pr(X),y=Pr(Y), so x+y≥1−θ. Draw independent pairs in the unconditioned law and consider the event that the first belongs to X and the second to Y. On that event choose an incident endpoint in each; the chosen endpoints are more than L apart. If the two pairs have any contact at distance ≤L then one of three assertions holds:

* the sum of the first pair is within 3L of a+b;
* the sum of the second pair is within 3L of a+b;
* the difference of their sums is within 3L of a−b.

For the last assertion, the two complementary endpoints are close; adding the errors from the two chosen endpoints gives 3L. The other assertions are the two crossed contacts. Each event has unconditioned probability ≤m, with conditioning on one whole pair in the difference case. Hence xy≤θ+3m. For θ<1/2 the larger of x,y is ≥1/4, so the smaller is ≤4(θ+3m). The larger is therefore at least 1−5η−87m as claimed. For θ≥1/2 this latter bound is already nonpositive.

## Recovering the product coefficients

Take a family with m→0 and E(L)→1. Keep only the pairs with exactly one endpoint in the interval J just obtained. The omitted coefficient squared norm is o(1). This changes the vector of off-diagonal native correlations by o(1) in ℓ²: use the mixed matrix identity, ||W_p||_HS≤√2||p||₂, and expand the difference bilinearly. Write B for the rectangular coefficient array with rows in J and columns outside. Its squared Frobenius norm tends to one. The two diagonal blocks of the native Gram matrix before diagonal replacement are BB* and the conjugate of B*B. Its other blocks vanish.

Let ν(b)=Σ_(a∈J)|B[a,b]|² denote column masses. In any outside interval of diameter 2L their sum is ≤m, since the corresponding pair sums all lie in one interval of diameter ≤7L. Cauchy–Schwarz bounds the short-gap squared off-diagonal contribution of the outside block by Σ_b ν(b)ν([b−L,b+L])≤m. Therefore the squared short-gap norm contributed by the central block tends to one. But ||BB*||²_HS=Σσᵢ(B)⁴≤(Σσᵢ(B)²)²→1. Equality in the limit forces σ₁(B)→1 and Σ_{i>1}σᵢ(B)²→0. Thus B is within o(1) in Frobenius norm of a unit product u(a)v(b).

Consequently two independent samples from |u|² have distance in [1,L] with probability tending to one. The missing diagonal implies Σ|u|⁴→0. Some interval of diameter L carries 1−o(1) of |u|²: take lower and upper τ-quantiles with τ→0 slower than the square root of the probability of distance >L. If their separation exceeded L the two tails would violate that probability bound. Trim u to this interval and renormalize. This proves necessity. Conversely the central block of any such product contributes exactly 1−Σ|u|⁴ on those lags, and the diffuse upper bound completes the proof.

The value 1 is sharp on every infinite ordinary B₃ row. Choose m central sites of diameter L, then n outer sites so far apart that their translates of the central cluster are separated by more than 10L and all outer sites are farther than L from the cluster. Give equal normalized weight to the mn cross sums. The pair-energy concentration is 1/n, and E(L)=1−1/m exactly. Take m,n→∞. The omitted outer-outer native correlations are at gaps greater than L.

PairLagConcentration.lean checks the two deterministic contact alternatives for integer endpoints and arbitrary masks. The analytic inequalities and inverse result above have written proofs. The companion exact regression exercises 38,880 weighted two-pair contacts, 30 mixed masks and 15 physical short-window estimates. It also checks the symbolic star formulas at 83,968 and 339,968 pair coefficients. See checks/check_pair_lag_concentration.py and receipts/pair-lag-concentration-checks.json. The inverse rules out simultaneous near-saturation and dispersion of all endpoint mass. A lower cubic count alone has not been shown to force that combination.
