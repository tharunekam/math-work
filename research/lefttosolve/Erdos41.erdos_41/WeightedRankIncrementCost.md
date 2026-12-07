# A universal inverse-square-root cost for rank increments at cubic price two

Let a₁<a₂<⋯ be any nonnegative integer B₃ row with a_i≤D i³. The same conclusions apply to varying finite rows capped through the upper endpoint of each sampled rank window. No dilation, modular structure or assumed gap regularity is required. Sample a real rank r with normalized dr/r on a moving interval [U,V], U≥1, log(V/U)→∞. Independently sample t∈(0,1) with probability density

    W(t)/I,    W(t)=sqrt((1+t)/(t(1−t³))),    I=∫₀¹ W(t) dt=2.8840592599….

Write a₀=a₁ when needed at the first ranks. For every 0<c<1,

    limsup P[a_floor(r)−a_floor(tr) ≤ c D(1−t³) r³]
       ≤ [sqrt(6D)/I−1] / [c^(−1/2)−1+(c−1)/2].           (1)

At D=2 the upper bound is strictly below **2.37%** at c=1/100 and below **11.8%** at c=1/10. These estimates concern all relative rank separations together, with the displayed explicit sampling weight. They are necessary tests on every cubic-capped row. They do not exclude the cap D=2.

## A finite difference-cloud estimate

Take integers m≥1, B≥2, n=Bm, h=m³, and assume the cubic bounds on [m,n]. Put Δ_ij=a_i−a_j for i>j and

    E_B=2 log B+2/m+16(8D+1)B/m+4B²/m².

The following is fully finite, and does not require any asymptotic averaging:

    [ Σ_(m≤j<i≤n) sqrt(1/i+1/j)/sqrt(Δ_ij+h) ]²
       ≤ E_B [1+log(D B³+1)].                              (2)

Use the symmetric weights v_ij=sqrt((1/i+1/j)/2) for all ordered pairs i,j. Deposit each on an interval of width h centered at its signed difference a_i−a_j, with density v_ij/h. Let V(s) denote the total density. The four-site discrepancy in ∫V² is a_i−a_j−a_k+a_l. Each coefficient is at most (1/i+1/j+1/k+1/l)/4 by the same arithmetic inequality as for ordinary pair sums. Thus the endpoint-multiplicity and shared-site counting in [PairWeightedCubicHorizon.md](PairWeightedCubicHorizon.md) apply after relabeling the two positive and two negative coordinates. More explicitly, each noncanceling ordered four-term fiber at a fixed displacement and one specified fixed coordinate has at most two completions by B₃. The triangular averaging kernel has integer sum one. This gives ≤2 log B+2/m for these rows. When a positive and a negative coordinate coincide, bound the product weight by 1/m, sum over ≤4n common sites and count pairs of sites at distance ≤h. Each nonzero such positive gap has its unique old pair and at least m permissible anchors between ranks m and 2m, giving at most 2(8D+1)h/m positive gaps by the uncancelled signed-triple argument in the cited proof. The diagonal and both signs add at most 16(8D+1)B/m+4B²/m² to ∫V². This proves ∫V²≤E_B at all prices D for which such a row exists.

The even test g(s)=1_{|s|≤Dn³+h}/sqrt(max(h,|s|)) has squared integral 2(1+log(DB³+1)). Opposite ordered orientations of i>j each contribute at least v_ij/sqrt(Δ_ij+h) to ∫Vg. Cauchy–Schwarz now gives (2).

## Uniform moving-rank limit

Put P(r)=a_floor(r)/r³ and G(r,t)=(a_floor(r)−a_floor(tr))/r³. Sample a moving dr/r window and take any weak subsequential law of (t,P(r),P(tr)), initially with t uniform on (0,1). These variables are bounded after discarding a vanishing initial logarithmic segment on any fixed interior t range. The global cap actually gives P(s)≤D for s≥1. In the limit G=P(r)−t³P(tr)≥0 and

    E[G | t]=(1−t³) P̄,   P̄=E[P(r)]≤D                         (3)

for almost every t. Indeed multiplicatively shifting the sampling interval by each fixed t changes bounded dr/r averages by at most a constant times |log t|/log(V/U). Integration against a continuous test of t identifies the two price marginals conditionally; independence of t and r gives (3). The convention near tr<1 has zero limiting weight on every compact t interval.

The finite bound (2) gives in this same limiting law

    ∫₀¹ sqrt((1+t)/t) E[G^(−1/2) | t] dt ≤ sqrt(6).          (4)

Here are details of the cutoff and the order of limits. First restrict η≤t≤1−η and replace x^(−1/2) by the bounded continuous function min(H,x^(−1/2)), taking its value H at zero. This clipped function is Lipschitz on [0,∞), with constant at most H³/2. Cover the moving rank window by multiplicative blocks [m,Bm], with fixed integer B; any partial end blocks have vanishing normalized length as log(V/U)→∞. Starting m at an integer and using integer endpoints changes only bounded initial and endpoint errors. In each block restrict r≥Cm for a fixed C>2/η, so floor(tr)≥m at large m. Now h/r³≤C^(−3). Replacing the clipped function at G by the one at G+h/r³ costs O_(η,H)(C^(−3)) in the normalized mean.

Over unit rectangles in (r,u=tr), the integral dr du/r² of the resulting expression is bounded by the sum on the left of (2), before squaring, with vanishing normalized error as m→∞ at fixed B,C,η,H. Indeed both old entries are constant in each open unit rectangle and the smooth rank factors change by O_(D,B,C,η,H)(1/m); discarding partial boundary rectangles or adding the neighboring full rectangles for the positive bound changes the normalized error by o(1). At r=i and u=j the integrand with measure factor is exactly sqrt(1/i+1/j)·min(H/i^(3/2),(Δ_ij+h)^(−1/2)), which is at most the summand in (2).

Taking m→∞ at fixed B gives block bound sqrt(2 log B [1+log(DB³+1)]). The removed bottom log C of each block costs at most O_(η,H)(log C/log B) in the full moving average. On windows beginning at small ranks, finitely many small blocks have vanishing normalized length. Next take B→∞ and then C→∞, obtaining sqrt(6) for the clipped, trimmed integral. Finally send H→∞ and η↓0 by monotone convergence. Weak convergence for the finite cutoffs uses only bounded continuous functions (or ignores the endpoints of the t interval, which have zero measure). This proves (4) without uniform integrability assumptions on individual small gaps.

## The numerical threshold

For Z=G/[D(1−t³)] one has E[Z|t]≤1. The tangent-line remainder

    b(z)=z^(−1/2)−1+(z−1)/2

is nonnegative for z>0 and decreasing on (0,1). Thus E[Z^(−1/2)|t]≥1+b(c)P[Z≤c|t]. Substituting in (4) gives (1). Closed-event upper semicontinuity on compact t ranges justifies the limsup, and W has integrable tails at zero and one.

For an integer-checkable quadrature set t=sin²θ and x=tan(θ/2). Then I is the integral on [0,1] of the decreasing function

    4 sqrt(((1+x²)²+4x²)/((1+x²)⁴+4x²(1+x²)²+16x⁴)).

The monotonicity follows from its original form 4(1+x²)^(−1)sqrt((1+t)/(1+t+t²)), with t increasing. The right and left sums using 16,384 equal intervals, rounding each function value down or up to multiples of 10^(−9), prove

    47251243395412 / 16384000000000 ≤ I ≤ 47253610418635 / 16384000000000.

The [independent integer audit](verify_rank_increment_cost.js) proves these bounds and both displayed D=2 percentages by exact square-root inequalities. The numerical [receipt](receipts/rank-increment-cost.json) records the rational endpoints. The moving row argument is a written proof; the scalar audit does not formalize the analytic limit.
