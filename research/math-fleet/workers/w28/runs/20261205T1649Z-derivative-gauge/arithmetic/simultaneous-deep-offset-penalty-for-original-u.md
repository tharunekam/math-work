# A single unbounded deep-offset penalty for the original U comparison

Assume a finite positive derivative of the ordinary Euler-ratio CDF at a fixed real 0<x<1. Take the registered short cutoff θ=4/7, U_m=V_0(m)(h_m+1/4), full short real comparison J_U, true ordered short terminal mass D_U and ordinary eligible pool S_U(X). The original true terminal horizon and unclipped real model are used throughout. For parent A write s=T_A, Q_A=1+xs, w=p−Q_A, and

    u=log s / log(sp/w).

Attach a nonnegative measurable penalty g(u) to the real short successors only, supported on 0<u≤1/2. Every sufficiently large such parent has w≤Q_A/(s−1)=x+O_x(1/s) on this support, so it lies inside the original short interval. Define the integrated budget I(g)=∫_0^(1/2)u g(u)du. There is a single fixed unchanged-U estimate, valid at every large horizon,

    D_U(X) − ∫_short [2.12+g(u)]dJ_U ≥ (1/2000−o(1))S_U(X)               (1)

for EVERY fixed g supported on (0,1/16] with I(g)≤1/10. No boundedness, continuity or upper envelope for g is needed. In particular choose

    g(u)=1/[10 u²(1+log(1/(16u)))²],      0<u≤1/16,

and zero otherwise. This gives (1) with a penalty that diverges simultaneously at all sufficiently deep offsets. At fixed w=s^(−B) as s→∞, the coordinate tends to 1/(B+2). For B>14 this g tends to (B+2)²/[10(1+log((B+2)/16))²]. Both g and the terminal test U are fixed independently of B and X. Equation (1) bounds the single complete signed comparison. It does not require a positive discrepancy on each individual depth band.

More precisely, among all measurable deep penalties for which the UNCHANGED U scalar comparison gives a uniform positive row gap above 2.12 times the registered short baseline, the supremum of I(g) is exactly

    141/625 = 0.2256.                                                       (2)

Every smaller positive budget can be achieved with an explicitly specified family of unbounded integrable penalties; the support and a logarithmic power can depend on that budget. At or above (2) this particular uniform scalar gap is impossible. This last assertion concerns the unchanged test, not an upper estimate on the actual Euler discrepancy.

## Exact row formula at arbitrary integrable penalties

Set h=h_A, t=1+h. In the limiting scalar comparison, the ordinary extra real cost relative to the parent U weight is

    C_g(t)=∫_(1/t)^(1/2) [(t u+1/4)/(t−3/4)]g(u)du,                      (3)

with zero value for an empty interval. When I(g)<∞, C_g(t)≤2 I(g) for t≥2 because u≥1/t and t/(t−3/4)≤8/5. Also

    lim_(t→∞) C_g(t)=I(g).

Indeed the linear-in-u part converges by dominated convergence. For the constant term use 1_(u≥1/t)/(tu)≤1 tending to zero pointwise against u g(u)du. If I(g)=∞ the limit is infinity by its nonnegative linear-in-u part, even if some finite row costs are already infinite.

At the original finite Euler rows, the exact relative V_0 real density in du is (log s/log p)(p/Q_A). It equals 1+O_x(1/log s) uniformly on this support. The true modeled terminal height is u(h+log p/log s)=tu+O_x(u/log s). The original lower endpoint η_A=a_x/[(A/s)log(4As)] gives

    1/u_min = t+O_x((loglog s+log(2+h))/log s).

In particular u_min=(1+o(1))/t uniformly. The true and ideal lower endpoints differ by o(1) in absolute length and, on their union inside the support, the integrand normalized by parent U is bounded by a constant times ug(u). Absolute continuity of the integral of ug controls this endpoint replacement by o(1) uniformly in h. The density and height errors also cost o(1) per parent U. These statements hold for each fixed g, with no claimed uniformity over a varying family of penalties. The cylinder bound gives h≥1−o(1). If a parent has h just below 1, the cost on u≤1/2 is still o(1) by the same endpoint argument.

Summing the full enlarged real rows therefore gives

    ∫_short g(u)dJ_U = Σ_eligible U_A C_g(1+h_A)+o(S_U).                 (4)

For completeness, enlarged parents with q=P⁺(A)>s have q comparable to s. Deleting q gives an earlier base of comparable time t' and a weight bound U_A≪U_(A/q)/q. At fixed base the reciprocal q sum costs O_x(1/log t'); the polynomial-cutoff pool estimate in sharp-unrestricted-core-gauge-and-marked-pairs.md makes the enlarged boundary o(S_U). Equation (3) is bounded by a constant at every non-initial row. Bounded initial parents have finite total contribution because the real arithmetic endpoint is positive at each, giving a compact u interval away from zero with integrable g. Thus (4) concerns the same original full J, including its unclipped terminal horizon.

## The budget and its sharpness

The registered scalar comparison from matched-arithmetic-breaks-scalar-successor-barrier.md gives a lower bound for D_U−2.12J_U equal, up to o(S_U), to the sum of the parent U weights times the scalar gap ratio

    L(t)=[(141/625)t−299/250+(159/100)/t]/(t−3/4),    t≥2.

It satisfies L(t)≥1/2000 and tends to 141/625. Subtracting (4) gives the true lower estimate weighted by L(t)−C_g(t). If g is supported on (0,1/16] then C_g=0 for t≤16. For t≥16 one has L(t)≥141/625−(299/250)/16=3017/20000, and C_g≤(5/4)[t/(t−3/4)]I(g)≤(80/61)I(g). The resulting L−C_g exceeds 1/2000 when I(g)≤1/10. This proves (1), including the stated g by substitution in the budget integral.

For any 0<I<141/625 choose σ∈(0,1/2) and η>0 small, and put

    g(u)=I η/[u²(1+log(σ/u))^(1+η)] for 0<u≤σ, and zero above.

The integral I(g) equals I. For t≥1/σ, ∫_(1/t)^σ g(u)du≤Iη t since u²g(u)≤Iη. Hence C_g(t)≤I(1+η/4)/(1−3σ/4). Choose first η and then σ small enough that this last value is strictly below the infimum of L(t) over t≥1/σ, using its positive limit 141/625. Smaller t see no penalty at all. This proves a uniform positive scalar gap for this g. Conversely, (3) gives lim(L−C_g)=141/625−I(g) for finite I(g); an infinite budget has unbounded limiting row cost. Consequently a uniform positive gap is impossible at or above the claimed supremum. The divergence obstruction for I(g)=∞ likewise applies to any scalar terminal test comparable to 1+h, by positive comparison of its extra row cost with (3).

The existing genuinely matched ℱ and its real clipped subintegral may also be removed in (1): the removal adds (2.12−1)J_(U,ℱ)+∫_ℱ g dJ_U+o(S_U), a nonnegative improvement to main order. For any already established complementary multiplier ρ and gap c S_U for the unchanged U, (4) likewise gives on its genuine remaining real model

    D_(U,rest)−∫_rest [ρ+g(u)]dJ_U ≥ [c−2I(g)−o(1)]S_U.

Only the previously matched subintegral is removed. The sole prerequisites beyond elementary integration are the named unpublished W28 Euler-row comparisons and the original registered matched-packet result. The infinite-depth model penalty narrows the required actual discrepancy. It supplies no upper bound on the genuine discrete small-offset successors.
