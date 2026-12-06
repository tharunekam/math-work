# Local probabilities of the infinite Euler tail between consecutive integer thresholds

Let the independent prime marks have probabilities P(B_p=1)=1/p, write w(p)=log(p/(p-1)), Y=Σ_p B_p w(p), and Y_Q=Σ_{p≤Q} B_p w(p). Q tends to infinity through integers. Set Z=Q(Y−Y_Q), λ=1/log Q, and J_p=Q w(p). Then 0<J_p≤1 for p>Q. Write ν(ds)=1_{0<s<1} ds/s. On k−1<z<k let g_k(z) be the density of ν^{*k} there, for any fixed positive integer k. On every compact subinterval of this open interval it is finite, continuous, and strictly positive: each of the k jumps has to exceed z−(k−1). For k=1 this is 1/z; for k=2 and 1<z<2 it is −2log(z−1)/z.

**Theorem.** Fix 0<α<13/30. If η→0 and η≥Q^{−α}, then, uniformly on each compact K contained in (k−1,k),
    
    P(z≤Z<z+η) = (1+o(1)) η λ^k g_k(z)/k! .             (1)

For any c>0, all z≥c, and any such η, one also has

    P(z≤Z<z+η) ≤ C_c η λ exp(−z/2).                       (2)

A fixed positive factor in the lower bound on η is harmless, by increasing α strictly within the stated range. Intervals may be open or closed: the full Bernoulli tail is nonatomic (or use intervals enlarged and reduced by o(η), with new lengths still in range).

## Bounds for individual prime jumps

The inverse to J=Q log(p/(p−1)) is p=(1−exp(−J/Q))^{-1}. On t/2≤J≤t≤1 this gives p≍Q/t and |dp/dJ|≍Q/t². Thus for every interval I of length η, the sum of odds 1/(p−1) over p>Q with J_p in I∩(t/2,t] is

    O(min(1,η/t)/log(Q/t)).                                (3)

For t≤η use the full dyad and the prime number theorem or Chebyshev's bound. For t>η, majorize the clipped interval by an interval of length comparable to η at J≍t (or use the whole dyad if η≍t). Its prime-coordinate length is ≍η Q/t². For X≍Q/t, this is at least a constant times X^{1−α}, since η/t≥Q^{−α}/t≥(Q/t)^{−α}. The prime number theorem in short intervals applies with an exponent strictly between 17/30 and 1−α. The constants are uniform as X≥cQ→∞. Endpoints truncated at Q only reduce this upper bound.

For fixed 0<δ<1, let μ_Q=λ^{-1} Σ_{δ<J_p≤1} (p−1)^{-1} δ_{J_p}. On [δ,1] these finite measures tend weakly to 1_{[δ,1]} ds/s, by PNT and partial summation. Moreover μ_Q([u,u+η))/η→1/u uniformly when u lies in a compact subinterval of (δ,1). Indeed the inverse map has relative interval width η/u+O_δ(η²+η/Q), and log p/log Q→1 there. Bound (3) gives a uniform O_δ(η) upper bound for μ_Q of every η-window, including clipped windows.

We also use

    E Σ_{J_p≤t} B_p J_p ≪ t/log(Q/t),           0<t≤1.     (4)

Indeed p≳Q/t and Σ_{p>X} 1/[p(p−1)]≪1/(X log X) by partial summation. For S_t=Σ_{J_p≤t} B_p J_p, convexity on [0,t] gives
    
    E exp(s S_t/t) ≤ exp((exp(s)−1) E S_t/t),   s≥0.      (5)

All constants in (4) and (5) are uniform for 0<t≤1. These estimates also hold if a fixed prime is excluded.

## Deleting one marked prime

Almost surely some tail prime is marked, by independence and divergence of Σ_p 1/p. There is a unique largest occupied dyad (t/2,t] among t=1,1/2,1/4,... . For a hit at z≥c, remove one marked prime in this dyad and apply the odds identity P(B_p=1)=(p−1)^{-1}P(B_p=0). Conditional on all retained marks in the unconditioned Bernoulli experiment, the deleted prime must belong to an η-window in the dyad, so its available odds sum is bounded by (3). All retained marks had size at most t, and their total must be ≥z−t. More explicitly, sum E[1_{B_p=0} odds(p) 1_{Z+J_p∈[z,z+η)} 1_{no retained jump>t}] over the dyad, and bound the sum pointwise by (3) times 1_{S_t≥z−t}. Multiple choices of a marked prime only increase the upper bound. By (4) and (5) at s=1, the resulting probability per dyad is at most

    C η λ t^{-1} exp(−max(z−t,0)/t).

Summing proves (2): for z≥c, exp(−z/t)≤exp(−z/2)exp(−c/(2t)) and Σ_{t=2^{-j}} t^{-1}exp(−c/(2t))<∞.

## First surviving layer of k marked primes

Let γ=inf K−k+1>0 and choose a fixed small dyadic δ<γ/4; further shrink it below as necessary. Large jumps have J_p>δ and their total odds are O_δ(λ) by (3), so the chance of at least m such marks is O_{m,δ}(λ^m) by the factorial-moment bound.

For at least k+1 large jumps, remove a large marked prime, sum its available odds under the η-window restriction using (3) on finitely many dyads, and retain at least k large marks. This contributes O_{k,δ}(η λ^{k+1}). If there are between 1 and k−1 large marks, remove one large marked prime as before. Originally the small jumps supplied at least γ since every large jump has size ≤1. This event persists after removal. At s=(1/2) log log Q, (4) and (5) imply P(S_δ≥γ)≪ λ^{γ/(2δ)}. This sector costs O_δ(ηλ^{1+γ/(2δ)}).

If there were no large marks, sum over the largest occupied dyad with t≤δ. As in the proof of (2), the retained small jumps supply at least z−t≥γ/2. Using (5) at s=(1/2)log log Q gives for this sector

    C ηλ Σ_{t=δ2^{-j},j≥0} t^{-1} λ^{γ/(4t)}.

Choose δ such that γ/(4δ)>k+1. The sum is O_δ(λ^{γ/(4δ)}) by geometric domination for Q large, so all sectors other than exactly k large marks are o(η λ^k).

For exactly k large marks the exact expression is the probability of no marked large primes times the ordered distinct-prime odds sum divided by k!, averaged over the independent shift S_δ. The first factor is 1+O_δ(λ). On dropping distinctness, the error in the odds sum, even without any interval constraint, is O_{k,δ}(λ^{k−1}/Q) for k≥2 since each individual odds is O(1/Q). This is o(η λ^k). The unrestricted tuple sum at starting coordinate v equals λ^k μ_Q^{*k}([v,v+η)).

Uniformly near K,

    μ_Q^{*k}([v,v+η))/η → (1_{[δ,1]} ds/s)^{*k}(v).

Here the right member denotes the density. For k=1 use the short-interval PNT above. For k≥2 integrate the local last-jump probability against μ_Q^{*(k−1)}. Off strips of fixed width ρ about v−δ and v−1 the last-jump approximation is uniform. The normalized integrand is bounded by O_δ(1) everywhere. The remaining measures converge weakly to a nonatomic compactly supported limit, so their masses in such strips are o_ρ(1) uniformly in v as ρ→0 (use the uniform convergence of their distribution functions). The interior integral converges uniformly, for instance by the same distribution-function convergence against the uniformly bounded-variation truncated reciprocal kernel. This also supplies a global η-window upper bound O_{k,δ}(η) directly by conditioning on one jump. Since E S_δ=O_δ(λ), we may replace v=z−S_δ by z in the limiting continuous density uniformly on K, controlling rare larger shifts by this global upper bound. On K, truncating below δ does not alter g_k. This proves (1).

## Consequences at a putative positive derivative

Work in log coordinate at an interior y>0. Finite upper two-sided local density of Y at y means P(|Y−y|≤r)≤C_y r for sufficiently small r, hence for all r>0 after increasing C_y. For any fixed A≥1, independence and P(Z≤1)→1 imply

    P(|Q(Y_Q−y)|≤A) ≤ C'_y(A+1)/Q .                        (6)

The bound is uniform in A≥0 because on that prefix event and Z≤1 the full law lies within (A+1)/Q of y. For a fine scale h with Qh=η in the range of (1), or any fixed bounded window translated and scaled by h, (2) and (6) imply

    P(Y∈y+hI, Q(y−Y_Q)≥c) ≪_{c,I,y} h/log Q

for every c>0 and fixed bounded interval I of positive length. Apply (2) to z=Q(y−Y_Q)+η inf I, partition nonnegative offsets ≥c into unit strips, and sum the resulting exp(−z/2) times (6). This includes all arbitrarily large positive parent offsets.

If the law of Y has an ordinary finite positive derivative D at y, the locally finite measures Q Law(Q(Y_Q−y)) converge vaguely to D ds, just as the full rescalings do. For clarity, let φ be compactly supported and Lipschitz. Condition on Z, which is independent of Y_Q and has mean O(λ). For Z≤1 the absolute difference of full and prefix integrals after multiplying by Q is O_φ(E Z) by (6). For Z>1 the difference is bounded by C_φ E[(1+Z)1_{Z>1}] by (6), hence O_φ(E Z). The vague limit follows by approximation. Reflecting the rescaled argument gives the same limit for Q(y−Y_Q).

For an interval [a,b] compactly contained in (k−1,k), 0<a<b, independence and (1) therefore give

    P(Q(y−Y_Q)∈[a,b] | Y∈y+hI)
       ∼ λ^k/k! ∫_a^b g_k(v) dv .                           (7)

Indeed the unconditional numerator is (1+o(1)) |I|η λ^k/k! times the prefix integral of g_k on [a,b], and the integral is asymptotic to (D/Q)∫_a^b g_k. The denominator is asymptotic to D h |I|. One may replace Q(y−Y_Q) on the left by Z: on the conditioning event their difference is O_I(η), and a fixed shrinking-boundary sandwich in (7) gives the same result. Both conclusions apply to the true totient ratio R=exp(−Y) at x=exp(−y) by differentiable change of variable. A signed interval in ratio coordinates becomes an interval in Y of length h(|I|/x+o(1)) and displacement O(h). The exact layer formula remains valid after this endpoint change by monotonicity.

At k=1 the limiting coefficient is log(b/a). These asymptotics resolve the sharp rare cost of multiplicatively narrow tail shifts above the short-interval-PNT cutoff. They concern a moving arithmetic prefix at every fixed interior centre. No estimate here proves a finite positive derivative or excludes one at a fixed point. In particular h≈Q^{-2} lies beyond the resolved single-jump range.

## Source for the prime theorem

Larry Guth and James Maynard, *New large value estimates for Dirichlet polynomials*, Annals of Mathematics 203 (2026), 623–675, https://annals.math.princeton.edu/2026/203-2/p06 . Its asymptotic for primes in intervals at every exponent strictly above 17/30 is used for (3) and the single-jump local asymptotic. All compound-tail estimates here are for independent prime Bernoulli marks with their exact odds.