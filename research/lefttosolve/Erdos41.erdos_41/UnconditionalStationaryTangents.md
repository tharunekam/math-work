# Stationary tangent singularity for every integer B₃ set

Let A be an arbitrary integer B₃ subset of the positive integers. Fix any b>1 and form the compact family of all vague limits, as T→∞, of μ_T=T^(−1/3)Σ_(a∈A)δ_(a/T). Zero is an allowed limit. For **every** dilation-invariant probability law Π on this family, Π-almost every tangent μ is singular with respect to Lebesgue measure and mutually singular with μ*μ and μ times its reflection under convolution. Every nonzero typical tangent further satisfies

    lim_(r↓0) log μ([0,r])/log r = 1/3.

Its restriction to any compact interval has finite s-energy for every 0<s<2/3. The positivity of the lower cubic density used in [StationaryTangents.md](StationaryTangents.md) is unnecessary for these conclusions. That stronger assumption gives the critical endpoint s=2/3 there.

## Recurrence at the origin

The finite B₃ triple count gives #A([0,X])≤C(1+X)^(1/3), so the tangent family is compact and every tangent satisfies μ([0,r])≤C' r^(1/3) and the signed capacity

    μ³{x+y−z∈U} ≤ 2|U|

for bounded open intervals U, by the finite signed uniqueness proof in StationaryTangents.md. The dilation Sμ(E)=b^(−1/3)μ(bE) is an invertible continuous map of the family. By recurrence for the inverse map, a.e. μ has a sequence k→∞ with S^(−k)μ→μ. If μ is nonzero, some continuous nonnegative test function of bounded support has positive μ-integral. Its integral against S^(−k)μ is positive on the subsequence. In the original coordinates this forces positive mass in every neighborhood of zero.

To obtain the exponent, take the measurable sets E_j={μ: μ([0,1])≥1/j}. Their union contains almost every nonzero μ. For Π-almost every μ in each E_j, its backward visiting times n_i to E_j have strictly positive asymptotic density (Birkhoff's theorem for the indicator; the conditional expectation of an indicator is positive almost everywhere on that event). Hence n_(i+1)/n_i→1. At each return,

    μ([0,b^(−n_i)]) ≥ j^(−1) b^(−n_i/3).

Monotonicity interpolates between successive n_i with an o(n_i) loss in the exponent. The universal upper bound on μ([0,r]) supplies the reverse exponent, proving the limit.

## Cross-energy and subcritical pair-energy

For every compact restriction with one variable in a fundamental shell [u,v]⊂(0,∞), v<bu, the annealed signed-capacity identity in StationaryTangents.md gives

    ∫ Σ_(k≥1) b^k μ³{x,z∈[0,R], y∈[u,v], |x+y−z|<b^(−k)} dΠ(μ) ≤ 4.

That estimate has no dependence on a lower counting bound. It implies finite near-diagonal reciprocal cross-energy almost surely on each chosen restriction. Its original proof of mutual singularity therefore applies unchanged. If μ has an absolutely continuous component, dominate a nonzero bounded density g on one such compact shell. Its autocorrelation is continuous and positive at zero. For all x in a sufficiently small positive interval starting at zero, integration of g(y)g(z)/|x+y−z| over y,z near the coincidence point diverges. By recurrence μ gives that interval positive mass. This contradicts finite reciprocal cross-energy. For the zero tangent all singularity statements hold directly. For a nonzero tangent the pair-difference convolution is locally finite by testing the signed capacity on a bounded interval and using μ([0,1])>0.

Let I be any compact interval. Write P_h=(μ|I)²{|y−z|<h}. Taking x∈[0,h] and invoking signed capacity yields μ([0,h])P_h≤6h. For each fixed ε>0 the exponent just proved implies μ([0,h])≥h^(1/3+ε) for all sufficiently small h. Therefore P_h≤6h^(2/3−ε), and the dyadic energy sum converges for every s<2/3−ε. Countably many rational ε and compact intervals suffice for the stated conclusion.

## A positive fraction of contacts with a cubic on arbitrary rank windows

For any strictly increasing enumeration f of an integer B₃ set, fix η>0, D<∞, l>0 and any nonnegative e_N→0 along dyadic ranks. Consider exponents k, N=2^k, at which some function F_N on the grid {i/N:N/2≤i≤N} satisfies

    F_N(v)−F_N(u) ≥ l(v−u) whenever u≤v,

and there are at least ηN ranks i in this interval with

    0≤f(i)/N³≤D,     |f(i)/N³−F_N(i/N)|≤e_N.

These exponents have upper Banach density zero. All ranks outside the chosen subset may be arbitrary, the global lower density may be zero, and no relation between the functions on different windows is assumed. In particular this applies to F_N(v)=α_N v³ for any 0<a≤α_N≤D' with an adjusted D. Allowing any fixed positive fraction of contacts strengthens the nearly-full-window obstruction in [NearCubicWindowFrequency.md](NearCubicWindowFrequency.md), with a qualitative frequency conclusion here.

Indeed let σ_N be the empirical measure of the contact values, assigning mass 1/N at each f(i)/N³. Its total mass is at least η and its support lies in [0,D]. Any interval of length h contains at most N(h+2e_N)/l+1 contact values, because their rank parameters have separations bounded by the inverse slope. Hence whenever μ_(N³) converges along contact windows, a further subsequence yields a limiting measure σ≤μ of mass at least η with σ≤l^(−1) times Lebesgue measure. To see the density bound first use bounded open intervals, the open-set inequality for weak convergence, and then regularity. Thus every cluster point of contact windows has a nonzero absolutely continuous component. If those exponents had positive upper Banach density, empirical averaging of the dyadic dilation of base 8 in the corresponding long blocks would give an invariant law dominating a positive-mass submeasure supported on such cluster points, as in TypicalRankGaps.md. The unconditional singularity contradicts this.

More generally the last argument needs only a subset of at least ηN actual shell values in a compact normalized interval and a bound of the form #(subset in I)/N≤Ch for every interval I of length h≥ρ_N with ρ_N→0. It applies to arbitrary target shapes producing that finite interval count. It does not impose a rate on the frequency or exclude sparse windows: [NearCubicSubsequenceWindows.md](NearCubicSubsequenceWindows.md) constructs infinitely many complete near-cubic windows in an integer B₃ sequence.
