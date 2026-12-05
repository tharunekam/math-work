# The mean cubic price on every moving logarithmic rank interval

Let a₁<a₂<⋯ enumerate an infinite integer B₃ set, including repeated summands in the uniqueness hypothesis. Write pᵢ=aᵢ/i³ and D=limsup pᵢ. If D is finite, every subsequential limit of the harmonic rank averages on intervals [M,N) with log(N/M)→∞ obeys an explicit two-time inequality. In particular, writing m,V for the limiting mean and variance of pᵢ, and B for Euler's beta function,

    1/√m + V/(4D^(5/2)) ≤ √54 / B(1/4,1/4).                       (1)

The bound on V below is strictly positive and explicit. Hence the pure cubic constant C₀=B(1/4,1/4)²/54=Γ(1/4)^4/(54π) applies already to every moving lower mean, with a positive improvement when the ceiling D is fixed. There is also an absolute improvement of the unrestricted limsup bound, even when D is unknown.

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
