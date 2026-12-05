# The mean cubic price on every moving logarithmic rank interval

Let a₁<a₂<⋯ enumerate an infinite integer B₃ set, including repeated summands in the uniqueness hypothesis. Write pᵢ=aᵢ/i³ and D=limsup pᵢ. If D is finite, every subsequential limit of the harmonic rank averages on intervals [M,N) with log(N/M)→∞ obeys an explicit two-time inequality. In particular, writing m,V for the limiting mean and variance of pᵢ, and B for Euler's beta function,

    1/√m + V/(4D^(5/2)) ≤ √54 / B(1/4,1/4).                       (1)

The nonproduct pair weight at the end strengthens (1) and raises the universal moving-mean lower bound above 1.55018657930360183985, without a price ceiling. The bound on V below is strictly positive and explicit. Hence the pure cubic constant C₀=B(1/4,1/4)²/54=Γ(1/4)^4/(54π) applies already to every moving lower mean, with a positive improvement when the ceiling D is fixed. There is also an absolute improvement of the unrestricted limsup bound, even when D is unknown.

The weighted fourth-moment endpoint with constant two comes from [WeightedQuarticTangents.md](WeightedQuarticTangents.md). The pure cubic power-weight limsup test is the companion result of the formal worker. The time correlation, mean/variance estimate, explicit dispersion and sharpness of the pure comparison are given below. They are analytic arguments; no Lean checker receipt is claimed for these statements.

## Physical normalization and logarithmic stationarity

At a rank scale r use the physical measure r⁻¹Σⱼδ_(aⱼ/r³). Along diverging log-width averages of r its limiting laws are invariant under every positive rescaling r↦tr. This follows from translation of continuous log time by log t; approximating by integer ranks changes compactly supported continuous tests by o(1). The B₃ interval count is O(1+length^(1/3)) uniformly in the origin. Thus limiting measures μ are atomless and relatively compact locally. Their monotone quantile Q(t) for rank t is the limit of a_(ceil(rt))/r³ at all continuity points of Q. The eventual price cap and elementary triple counting give c t³≤Q(t)≤D t³ for all t>0 with an absolute c>0. See [stationary rank sampling](StationaryRankSlopeCollapse.md) for the inverse-function passage and the transfer between real and discrete harmonic rank.

Set P(t)=Q(t)/t³. The joint law of (P(st))_{t>0} equals that of (P(t))_{t>0} for each s>0; choose a fixed one-sided quantile at its countably many jumps. For each fixed t, the probability of a jump is zero: integrate jump indicators over a rank shell and use stationarity. In particular the marginal P(1) is the limiting harmonic price law, as also seen by averaging t over [1,2]. It takes values in [c,D].

For a nonnegative weight b∈L⁴(0,1) let ν_b be the pushforward of b(u)du by Q on 0<u<1. The endpoint estimate is

    ‖ν_b*ν_b‖²₂ ≤ 2 ∫₀¹ b(u)⁴du.                                    (2)

The constant is two because our physical unit is r³, even when Q(1)≠1. For example, for bounded continuous rank weights apply the primitive bound to the first floor(r) vertices with weight b(j/r)/r at spacing 1/r³. Each signed displacement has primitive mass ≤2r⁻⁴Σ b(j/r)⁴, giving the stated Lebesgue density bound for the fourfold convolution; the shared-coordinate terms vanish. Smoothing at zero gives (2) as in the weighted endpoint note. Rank quantile convergence gives ν_b directly. Approximation and monotone truncation cover measurable weights. Equivalently Q pushes du to μ and, since μ is atomless, there are no positive-length fibers of Q; a rank weight can also be represented as a weight on μ. For each individual tangent (2) holds simultaneously for all weights, by first taking a countable dense family.

## The critical two-time inequality

For every bounded nonnegative measurable function k on price space,

    ∫₀¹ t^(−1/4) E[ k(P(1))k(P(t)) / √(P(1)+t³P(t)) ] dt
        ≤ √( (3/2) E[k(P(1))⁴] ).                                  (3)

Take α<1/4 tending upwards, β=(1−α)/3, ε=4β−1. In (2) use b(u)=u^(−α)k(P(u)). Test ν_b*ν_b against φ(s)=s^(2β−1)e^(−s) for s>0. Its squared L² norm is 2^(−ε)Γ(ε). By Cauchy–Schwarz for the spatial test, then for the probability law, the expected integral is at most

    [ 2·2^(−ε)Γ(ε) E(k⁴)/(3ε) ]^(1/2),

using 1−4α=3ε and stationarity. Multiplication by ε sends this upper bound to √(2E(k⁴)/3).

In the lower half of the rank square set v=tu, 0<t<1, and double by symmetry. With Z=P(u)+t³P(tu), the test integral is

    2∫₀¹ u^(3ε−1)∫₀¹ t^(−α) E[k(P(u))k(P(tu)) Z^(2β−1)e^(−u³Z)] dt du.

Because 0<c≤P≤D, replacing the exponential by one costs O(1) uniformly as ε↓0: the additional factor is O_D(u³), and the remaining t power is integrable. The stationary law replaces the joint pair with P(1),P(t). Integrating u gives 1/(3ε). Dominated convergence now proves (3). Truncation extends (3) to nonnegative k∈L⁴ of the price law. The same proof permits any bounded nonnegative observable of the full rescaled stationary environment in place of k(P).

For k=1 let m=E P(1), V=Var P(1). For Z=P(1)+t³P(t), one has EZ=m(1+t³) and Var Z≥(1−t³)² V by the reverse triangle inequality in L². On Z≤D(1+t³), the second derivative of z⁻¹ᐟ² is at least 3/[4D^(5/2)(1+t³)^(5/2)]. Taylor's inequality around the mean yields

    E Z⁻¹ᐟ² ≥ 1/√(m(1+t³)) + 3(1−t³)²V/[8D^(5/2)(1+t³)^(5/2)].

The integral I=∫₀¹ t^(−1/4)(1+t³)^(−1/2)dt equals B(1/4,1/4)/6. The integral with an additional factor ((1−t³)/(1+t³))² is (2/3)I. Indeed y=t³/(1+t³) changes the ratio to the mean of (1−2y)² for a symmetric Beta(1/4,1/4) variable, since both integrands on the half interval are symmetric about 1/2. The beta variance gives 2/3. Substitution in (3) proves (1).

## An explicit lower bound on stationary price variance

The full physical tangent, including ranks above one, has the signed capacity

    μ^⊗3{ |x+y−z|<1 } ≤ 4.                                          (4)

The arithmetic proof is [uncancelled signed-triple packing](StationaryTangents.md). We can integrate (4) over the tangent law, writing its left side as the rank-volume integral of the indicator |Q(u)+Q(v)−Q(w)|<1.

Fix 0<h<1 and write K=(2+h)²/(1−h)². The variance must satisfy

    V ≥ m²/(eK) · exp(−108m/[h B(1/3,1/3)]).                        (5)

To prove it, set s=m(u³+v³)≥1, e'=m w³−s∈[−h,h], and x=u³/(u³+v³). The actual random difference has mean −e'. Its centered L² norm is at most (u³+v³+w³)√V ≤ (2+h)s√V/m by the triangle inequality and stationarity. Chebyshev therefore gives probability ≥1−KVs²/m² for |Q(u)+Q(v)−Q(w)|<1. The positive Jacobian is

    du dv dw = [x(1−x)]^(−2/3) s^(−1/3)(s+e')^(−2/3) dx ds de'/(27m).

The x-integral is B(1/3,1/3). Averaging over e' uses convexity of (s+e')^(−2/3), giving ≥2h s^(−2/3). If V=0 these inequalities force infinite rank volume in (4). If V>0 let R=m/√(KV). When R≥1, integrate over 1≤s≤R, where the probability bound is nonnegative. Formula (4) implies

    4 ≥ [2h B(1/3,1/3)/(27m)] · [log R − (1−R⁻²)/2].

Rearranging yields (5). The case R<1 is immediate. The argument uses only the pointwise common signed capacity and the first two one-time price moments of a stationary law.

For the absolute consequence one can use any fixed D₁>C₀ and 0<h<1. Every infinite B₃ sequence satisfies

    limsup aᵢ/i³ ≥ min(D₁, C₀ + C₀^(7/2) exp(−108D₁/[hB(1/3,1/3)])
                                     / [2 D₁^(5/2) e K]).

Indeed D≥D₁ already suffices. Otherwise m≤D≤D₁. Inequality (1) implies m≥C₀ and
D−C₀ ≥ C₀^(3/2)V/(2D₁^(5/2)) using the tangent-line bound on 1/√D. Apply (5) and m∈[C₀,D₁]. For D₁=1.02 and h=0.92, the explicit increment is approximately 2.16·10⁻¹⁴; the main change is the inequality for the entire harmonic price law, not decimal precision at its endpoint.

## Exact norm of the pure cubic comparison

For a nonnegative density f on the physical half-line, set g(s)=e^(3s/4)f(eˢ). Changing variables in f*f gives

    e^(s/2)(f*f)(eˢ)=∫₀¹ [x(1−x)]^(−3/4) g(s+log x)g(s+log(1−x)) dx.

Minkowski and Hölder give ‖f*f‖²₂≤B(1/4,1/4)²∫₀^∞ t²f(t)⁴dt. The constant is sharp: take g to be the indicator of a log interval of length L and let L→∞. At each fixed pair of shifts, the relative measure of the common overlap tends to one, and the kernel is integrable. For the model Q(u)=m u³ the corresponding physical density is f(t)=b((t/m)^(1/3))/(3m^(1/3)t^(2/3)); substituting shows the exact best factor in (2) for this comparator is B(1/4,1/4)²/(27m). The additional term in (1) and the strict improvement (5) use properties of an actual B₃ rank law beyond this homogeneous comparison.

## The moving-mean bound holds for arbitrary rows without a price ceiling

Let F be any increasing finite or infinite integer B₃ row. Write pᵢ=aᵢ/i³ at all its ranks. Take any sequence of such rows, which may vary, with intervals [M,N) within their ranks and W=log(N/M)→∞. Then

    liminf (1/W)Σ_{M≤i<N} pᵢ/i ≥ c_* > C₀.

For every h∈(0,1) one may take c_* to be the unique positive solution of

    c_* = C₀ (1 + exp(−108 c_*/[hB(1/3,1/3)]) / (16 e² k²))²,
                 k=(2+h)/(1−h).                                     (6)

The right side is strictly decreasing, is greater than C₀ at C₀, and tends to C₀ at infinity. In particular the same fixed lower bound holds on every moving logarithmic rank interval of any single infinite B₃ set, irrespective of the upper limit of its individual prices. It also prohibits arbitrarily long multiplicative stretches of prices capped below c_* uniformly across finite rows.

**Obtaining a finite-mean stationary law.** It suffices to consider a subsequence along which the original harmonic averages tend to a finite value m₀. Trim the first and last √W units of log scale and sample r according to d(log r) in the remaining window. This loses o(1) of the sampling probability; nonnegativity bounds the trimmed mean by m₀+o(1). Every fixed rescaling r↦tr remains in the original window for large W. For fixed t>0 the variables a_(ceil(rt))/(rt)³ have bounded expectations at most m₀+o(1). Indeed moving from real ranks to neighboring integers changes the harmonic coefficient of each interior price by a 1+o(1) factor uniformly, and all such ranks go to infinity. The boundary terms may be upper bounded by including their full integer cells, still within the original window.

Translated B₃ packing gives local compactness of the physical measures without any price cap. Along subsequences their sampled laws tend to a stationary law with the same signed capacity (4). The limiting measures have unbounded total mass almost surely: for any fixed integer j the physical position of rank 2j in scaled units is tight in law by the preceding finite first-moment bound. Thus with probability at least 1−η a fixed compact interval contains at least j limiting mass, on taking its endpoint sufficiently large. Cutoffs or atomlessness permit passage to the limit. Let η decrease to zero and then j increase. All finite-rank quantiles are therefore defined. At each positive rank they are almost surely continuity points, by the stationary countable-jump argument. The continuous-mapping theorem and lower semicontinuity of the nonnegative first moment yield m=E P(1)≤m₀. Triple packing still gives the universal lower price bound c>0. No upper or second-moment bound is needed.

The proof of (2) applies to each such tangent: its quantiles on ranks [0,1] have finite physical support since mass eventually exceeds one. In (3) use bounded k first. The error from discarding e^(−u³Z) is at most a fixed multiple of u³ E[Z^(2β)]; for β close to 1/4, concavity bounds this uniformly by the finite mean and stationarity. The previous limit argument is unchanged. Jensen with k=1 gives m≥C₀.

**A first-moment dispersion inequality.** Let d=E|P(1)−m|. For any positive random Z with finite mean z₀, convexity and Taylor's lower bound on the lower half-line give

    E Z⁻¹ᐟ² ≥ z₀⁻¹ᐟ² + 3(E|Z−z₀|)²/(32 z₀^(5/2)).

In fact subtract the tangent at z₀, keep the remainder only on Z≤z₀, bound its curvature below there, and apply Cauchy to (z₀−Z)₊, whose mean equals half the mean absolute deviation. For Z=P(1)+t³P(t) the L¹ reverse triangle gives E|Z−EZ|≥(1−t³)d. Performing the same two beta integrals in (3) yields

    1/√m + d²/(16m^(5/2)) ≤ 1/√C₀.                                  (7)

On the signed model slab of (5), the centered actual signed mismatch now has L¹ norm at most (2+h)sd/m. Markov gives success probability at least 1−ksd/m. If d=0 the integrated signed capacity diverges; otherwise take R=m/(kd). When R≥1, the geometric integral becomes

    4 ≥ [2hB(1/3,1/3)/(27m)]·(log R−1+1/R).

Thus d≥m exp(−54m/[hB(1/3,1/3)])/(ek), also true if R<1. Substitute this in (7) to obtain m≥C₀(1+exp(−108m/[hB(1/3,1/3)])/(16e²k²))². Monotonicity gives m₀≥m≥c_*, completing the cap-free proof. The first-absolute-moment form matters because a bounded sequence of harmonic means need not bound the second moments or prevent occasional prices from becoming arbitrarily large.

At h=23/25, with a comparison ceiling 51/50, outward-rounded exact-integer endpoints give C₀+1.9·10⁻¹⁵ as a conservative cap-free moving-mean lower bound and C₀+2.1·10⁻¹⁴ for the unrestricted individual limsup. The [standalone rational interval computation](stationary_mean_price_bounds.js) evaluates both beta integrals by positive geometric tails and the exponential by a range-reduced Taylor series. The [full enclosures](receipts/stationary-mean-price-bounds.json) include all constants and both absolute lower bounds.

## Nonproduct pair weights give an unconditional moving mean above 1.55

The discrete worker sharpened the primitive quadruple estimate by placing a weight directly on each pair. Define

    J=√2 ∫₀¹ dt/√[t(1−t+t²)],       C₁=J²/6=1.55018657930360183984401948….

The nonproduct pair envelope and J are that worker's construction, with an [effective finite cutoff proof](PairWeightedCubicHorizon.md). We extend its limsup barrier here to the unconditional lower mean over every diverging logarithmic rank interval.

For each quantile tangent Q let H≥0 be an integrable rank function on (0,1). If W(u,v)²≤(H(u)+H(v))/2 and ω is the image of W(u,v)du dv under (u,v)↦Q(u)+Q(v), then

    ‖ω‖²₂ ≤ 2∫₀¹ H(u)du.                                             (8)

Indeed the product of two weights W(i,j)W(k,l) is ≤(H(i)+H(j)+H(k)+H(l))/4. At each nonzero displacement the primitive quadruples use a specified value in any coordinate at most twice. Lattice normalization and approximation at zero give (8) just as for (2). First prove it for a bounded continuous rank envelope and the maximal square-root weight. Approximate a general nonnegative H in L¹ by such envelopes. The maximal pair weights then converge in L²(du dv) by |√s−√t|²≤|s−t| and hence converge in L¹ on the unit square. Weak lower semicontinuity gives (8) for the maximal weight. Any smaller nonnegative weight gives a dominated image measure.

For every bounded nonnegative observable k of price, the stationary pair inequality now reads

    ∫₀¹ E[ √((k(P(1))+t⁻¹k(P(t)))/2) / √(P(1)+t³P(t)) ] dt
          ≤ √( (3/2) E k(P(1)) ).                                   (9)

Use H(u)=u^(−1+ε)k(P(u)), the maximal W from (8), and the same spatial test argument with φ(s)=s^(−1/2+ε/6)e^(−s). Its squared norm is 2^(−ε/3)Γ(ε/3). The expected test integral times ε has upper limit √(6 E k). For the lower expression put v=tu≤u: the remaining rank dependence is 2u^(−1+ε), and the square-root numerator is √((k(P(u))+t^(−1+ε)k(P(tu)))/2). Discarding the exponential costs O(1) because the extra factor u³Z multiplies Z^(−1/2+ε/6), whose resulting positive power has uniformly bounded expectation from the first moment. The factor at t=0 is O(t⁻¹ᐟ²), also integrable. Stationarity, integration in u, and dominated convergence prove (9). As in (3), one can take k of the full stationary rescaled environment.

Write w(t)=√((1+t⁻¹)/2)/√(1+t³) and ρ=(∫ w(t)((1−t³)/(1+t³))²dt)/(∫w(t)dt) on (0,1). Then 2∫w=J. In particular w is decreasing since w(t)²=1/[2t(1−t+t²)] has increasing denominator. Thus at least half its integral lies in [0,1/2], giving ρ≥49/162. The two earlier Jensen estimates applied to (9) at k=1 give

    1/√m + (3ρ/32) d²/m^(5/2) ≤ 1/√C₁,
    1/√m + (3ρ/8) V/D^(5/2) ≤ 1/√C₁       when a ceiling D is available.

The signed-capacity bounds on d and V are unchanged. Consequently (6) holds with C₀ replaced by C₁ and 1/16 replaced by 3ρ/32. This transfers the larger constant and a strict gain to the lower moving harmonic mean uniformly over all finite or infinite integer B₃ rows. The fixed comparison ceiling 1551/1000, h=23/25 and ρ≥49/162 already yield the explicit lower value

    1.550186579303601839854761618980… .

The numerical enclosure uses J=2√2 Σ_{j≥0}Tⱼ, where T₀=1 and T_(j+1)/Tⱼ=(2j+1)²/((4j+3)(4j+5))<1/4. This follows by expanding (1−x²+x⁴)⁻¹ᐟ², integrating [x²(1−x²)]ʲ and using the beta recurrence. The updated [exact interval replay](stationary_mean_price_bounds.js) includes both weight choices and their [full enclosures](receipts/stationary-mean-price-bounds.json).

An implication for individual deadlines also needs no cap. Fix thresholds 0<t<s below the proved unconditional lower mean. There exists an absolute log-width H depending on s for which every sufficiently long rank interval contains some i with pᵢ≥s, uniformly over all rows. Otherwise a sequence of entirely smaller windows would contradict the mean bound. After such a rank, monotonicity aⱼ≥aᵢ implies pⱼ≥t as long as j/i≤(s/t)^(1/3). Partition an arbitrarily long log window into consecutive blocks of width H plus a fixed margin for these successors, accounting only for whole blocks. This gives positive lower logarithmic Banach frequency of pᵢ≥t uniformly over all rows. In particular violations of the unit cubic deadline occur with positive uniform lower logarithmic frequency.

Finally C₁ is the sharp homogeneous comparator for arbitrary rank envelopes in (8). For Q(u)=m u³ on all u>0, take the maximal W. Set r³=u³+v³, x=u³/r³, y=log r and G(y)=eʸH(eʸ). In the pair density at mr³, after multiplication by 9m r^(3/2), the x-integrand becomes

    [x(1−x)]^(−2/3) √[(x^(−1/3)G(y+log(x)/3)
                        +(1−x)^(−1/3)G(y+log(1−x)/3))/2].

The square-integrated norm in physical sum becomes 1/(27m) times the square-integrated log-y norm of this x-integral. Minkowski gives an upper constant (1/(27m)) times the square of the integral in x with both G factors replaced by 1, times ∫H. The substitution x=t³/(1+t³) and symmetry evaluate the x-integral as 3J. Thus the exact norm ratio is at most J²/(3m), sharp by taking G to be indicators of increasingly long log intervals. For the lower bound at sharpness, restrict x away from the two endpoints so that both translates of G equal one on a log interval losing only O(1) of its length; then expand the x interval to (0,1). The full positive-envelope test therefore reaches its homogeneous threshold precisely at C₁. The strict signed-dispersion correction is additional.
