# Logarithmic occupation laws for the exact counting and rank quotients

For any infinite B₃ set A of positive integers write C(X)=#(A∩[1,X]) and let f(n) be its increasing enumeration, starting at n=1. Define

    u(X)=C(X)/X^(1/3),     v_n=n/f(n)^(1/3).

Average u(X) on any intervals [U,V] of logarithmic lengths log(V/U)→∞, with probability dx/(x log(V/U)). Average v_n on any integer rank intervals [m,M] with log(M/m)→∞, giving each rank probability proportional to 1/n. Every weak limit of either family of probability distributions is of the form

    w δ₀ + ν,    0≤w≤1,    ν absolutely continuous on (0,∞).

The B₃ triple count bounds both quotients above uniformly. Thus, for a hypothetical positive lower cubic density counterexample, every such law is wholly absolutely continuous on a compact subinterval of (0,∞). The corresponding logarithmic rank laws for f(n)/n³ are also absolutely continuous in this case by the smooth transformation z↦z^(−3). Without positive lower density this transformation on the compactified range may give an atom at infinity.

In particular let E⊂(0,∞) be a fixed compact Lebesgue-null set. For every η>0 there are a width δ>0 and a logarithmic length L such that any value band of log length ≥L has weighted fraction at most η with dist(u(X),E)≤δ. The same holds on rank bands for v_n. These statements allow the bands to drift and do not assume a limiting quotient or a unique tangent law. A nonzero periodic or irregular logarithmic occupation distribution concentrated on a Cantor null set is excluded.

## The value parameter

Consider μ_X=X^(−1/3)Σ_(x∈A)δ_(x/X) in the compact closure of its dilation orbit for X≥1 (the bounds from finite B₃ triple counting give compactness). The laws obtained by averaging μ_X on the same logarithmic bands have subsequential weak limits Π concentrated on the tangent family. Every such Π is invariant under every fixed normalized dilation S_r μ(G)=r^(−1/3) μ(rG): translating a logarithmic interval by log r changes the average of a bounded continuous function by at most 2||g||∞ |log r|/log(V/U). If a backward shift reaches X<1, its finite initial part can be discarded. Every tangent is atomless by the signed triple capacity. Consequently μ↦μ([0,1]) is continuous at every tangent in the orbit closure, so the limiting distribution of u(X) is the law of μ([0,1]) under Π.

By [UnconditionalStationaryTangents.md](UnconditionalStationaryTangents.md), almost every nonzero μ under Π is singular with positive mass in every neighborhood of zero. The cumulative function C_μ(r)=μ([0,r]) has derivative zero at Lebesgue-almost every r>0, by the differentiation theorem for singular measures. For each such μ, put z_μ(r)=r^(−1/3) C_μ(r). On 1≤r≤2 it is differentiable almost everywhere, with

    z'_μ(r) = −C_μ(r)/(3r^(4/3)) < 0     almost everywhere.

For completeness, a function having nonzero derivative almost everywhere on an interval sends the uniform source law to an absolutely continuous measure. Indeed, for every point x with nonzero derivative there is a positive integer j such that |z(y)−z(x)|≥|y−x|/j whenever 0<|y−x|<1/j. Group those points by j and partition the domain into intervals shorter than 1/j. On each resulting subset the inverse of the restricted function is j-Lipschitz, and Lipschitz maps send sets of zero length to sets of zero length, also in the outer-measure sense. Thus the inverse image of each target null set is null. This applies equally to dr/r sampling on [1,2].

Full dilation invariance makes the distribution of z_μ(r) identical to that of μ([0,1]) for each fixed r. Average in r on [1,2] and use Tonelli: nonzero tangents contribute only an absolutely continuous law, and zero tangents contribute δ₀. This proves the first assertion.

## A deterministic transfer between rank and value

This transfer holds for every strictly increasing sequence of positive integers. For any smooth function ψ compactly supported on (0,∞), there is a finite constant C_ψ such that, for all f(1)≤U≤V,

    |Σ_(U<f(n)≤V) ψ(v_n)/n − (1/3) ∫_U^V ψ(u(X)) dX/X| ≤ C_ψ.

Use right-continuous counting, put t=log X and w(t)=log u(e^t). Between consecutive jumps w has slope −1/3. At f(n) for n≥2 it jumps by δ_n=log(n/(n−1)), ending at log v_n. Take a bounded primitive Φ of s↦ψ(e^s). Integrating the smooth stretches and accounting for jumps in Φ(w) gives the stated integral with jump terms ∫_(log v_n−δ_n)^(log v_n) ψ(e^s)ds, up to the uniformly bounded endpoint difference of Φ. Each jump term differs from ψ(v_n)/n by O_ψ(δ_n²+|δ_n−1/n|), and the sum over all n≥2 of these errors is finite. This proves the estimate with no assumptions on the size of f(M) relative to f(m).

To transfer to arbitrary rank bands, first take a subsequence giving a rank law Λ. Fix any 0<a<b. For each band retain the interval from the first to the last rank whose v_n lies in [a,b]. If there are no such ranks its contribution inside (a,b) is zero. Call the two endpoints i,j. Tests ψ supported compactly inside (a,b) vanish outside [i,j] in the original band. Pass to a subsequence so log(j/i)/log(M/m) tends to θ∈[0,1], treating intervals with fewer than two qualifying ranks as length zero. If θ=0, the total normalized weight on the retained span tends to zero. Otherwise log(j/i)→∞ and, since v_i,v_j∈[a,b],

    log(f(j)/f(i)) = 3 log(j/i) + O_(a,b)(1).

Use U=f(i), V=f(j), discarding or including rank i at a cost O(1) before normalization. Along a further subsequence the corresponding value laws have a weak limit Λ_value. The transfer shows

    ∫ψ dΛ = θ ∫ψ dΛ_value

for all smooth ψ compactly supported in (a,b), since Σ_(m≤n≤M)1/n=log(M/m)+O(1). Hence Λ restricted to (a,b) is absolutely continuous. A countable cover proves the rank conclusion. When both counting quotients are bounded away from zero, one can compare the full corresponding value and rank bands directly.

Finally, if the uniform compact-null-set exclusion failed, there would be logarithmically growing bands with a fixed positive fraction in successively shrinking closed neighborhoods of E. Take a weak limit of their quotient laws. The closed-set inequality on every fixed neighborhood, then continuity from above, would give that limit positive mass on E, a contradiction. The result restricts the distribution of any positive-liminf example but permits absolutely continuous, nonconstant occupation laws.

## Natural-number cutoffs in the upstream statement

All value-law conclusions also hold for the exact natural-number sequence (A∩{1,…,n}).ncard/n^(1/3), sampled with weights 1/n. On [n,n+1) the numerator is C(n). The uniform cubic upper count gives sup u<∞, and hence |u(x)−u(n)|≤C/n on this interval. For every bounded Lipschitz test the difference between its log-integral on the interval and its value at n times 1/n is O(1/n²), including the replacement of log(1+1/n) by 1/n. Summing costs O(1) uniformly over bands, which disappears after logarithmic normalization. The possible element 0 of the original A⊂ℕ never enters C and may be removed, preserving B₃.

## The support and lower density in an ergodic component

For an ergodic invariant law of the full dilation flow concentrated on nonzero tangents, let Λ be its counting-quotient law. Write a=ess inf Λ and b=ess sup Λ. Then a<b and Λ is equivalent to Lebesgue measure on (a,b). Moreover on every [α,β]⊂(a,b) with α>0 its density has a strictly positive lower bound. This also proves that the essential range is the whole interval [a,b].

Indeed write Z(t)=e^(−t/3) μ([0,e^t]). Its paths are continuous because the tangents are atomless, and for v≥u they satisfy Z(v)≥e^(−(v−u)/3)Z(u) by monotonicity of cumulative mass. The sets {Z(0)>β} and {Z(0)<α} both have positive probability. By flow ergodicity there is L>0 for which

    q=Pr[Z(0)>β, Z(L)<α] > 0;

for example the long-time average of the transition probabilities between those two events tends to the product of their probabilities. For any α≤s<t≤β a path in this event must descend through [s,t]. Take the first hit of s and the last hit of t preceding it. Between the two times the value lies strictly in (s,t), and the one-sided exponential speed bound forces the elapsed time to be at least 3 log(t/s). Stationarity and integration give

    L Λ((s,t)) = E ∫_0^L 1_{s<Z(u)<t} du ≥ 3q log(t/s).

Thus on [α,β] the occupation law dominates (3q/L) dz/z. Its reverse absolute continuity and lack of endpoint atoms were proved above; in particular it cannot be concentrated at a single positive value. This yields the claimed local lower bound and equivalence. Nonergodic occupation laws can mix components with different intervals.

## An explicit positive variance bound in a positive-liminf candidate

Suppose c>0 is a lower bound for C(n)/n^(1/3) at all sufficiently large n. Take an integer J with J c³>72·17^(2/3), and put

    A=log(1+1/(51·8^J)),    h=A/4,    L=log(17·8^J)+1.

The finite extremum alternative in [Multiscale.md](Multiscale.md) implies that every sufficiently late natural window [H,17·8^J H] contains two points whose log quotients differ by more than A: the other inequality J c³≤24·17^(2/3)(2+1/H) is impossible. It follows that on every sufficiently late real log interval of length L, the oscillation of W(t)=log u(e^t) exceeds 4h. Use H=ceil(exp(start)); the extra 1 in L absorbs this endpoint rounding.

For every real center z, any interval of length L+6h contains log-time of length at least 3h on which |W(t)−z|>h. Choose a point in its middle length-L interval where |W(t)−z|>2h, possible by the oscillation. At a high point the inequality W(s)≥W(t)−(s−t)/3 for s≥t keeps W above z+h for the next 3h. At a low point the same inequality backward keeps W below z−h for the preceding 3h. Both segments stay inside the enlarged interval. Partitioning long log bands into such blocks shows that their limiting fraction outside (z−h,z+h) is at least 3h/(L+6h), uniformly in z. In particular the lower limit of the variance of log u on any growing bands is at least

    3h³/(L+6h).

The same lower bound holds for the 1/n-weighted natural cutoff log quotients: under positive lower density these log values stay in a fixed compact interval, and their variation on [n,n+1) is at most 1/(3n). The transfer identity above also gives it for the logarithmic rank laws of log v_n. This is a quantitative dispersion statement for actual occupation mass, beyond existence of exceptional high and low cutoffs.

For an exact finite check of the transfer formula, the cubic power test gives the rational identity

    ∫_U^V C(X)³ dX/X²
      = Σ_(U<f(n)≤V) [n³−(n−1)³]/f(n) + C(U)³/U−C(V)³/V.

It follows by telescoping C(X)³/X on each constant-count stretch and including each jump explicitly.

## Detecting cubic mass by two fixed integer dilations

Let q,r>1 have irrational log ratio (in particular q=2,r=3). For every m>0 there is c(m,q,r)>0 with the following uniform statement. Along any growing logarithmic bands of any positive integer B₃ sets whose mean of u(x)³ has lower limit at least m,

    liminf  (1/log(V/U))∫_U^V [|u(qx)−u(x)|³+|u(rx)−u(x)|³] dx/x ≥ c(m,q,r).

The sets may vary with the bands. Under positive lower cubic density this gives a fixed positive fraction of cutoffs on every long band where at least one of the two normalized counting changes exceeds a fixed positive amount. Integer factors q,r allow the same assertion with natural cutoffs and 1/n weights: for x∈[n,n+1) at most q or r new integers enter C(qx),C(rx), and the difference of the normalized quotients tends uniformly to zero as n→∞. Thus this strengthens the earlier exclusion of simultaneous eventual asymptotic identities at two factors in [Multiscale.md](Multiscale.md).

A short proof uses the common compact space from [HarmonicSignedMoment.md](HarmonicSignedMoment.md). A limiting stationary law with both defects zero would give v_μ(qx)=v_μ(rx)=v_μ(x) at all x>0, by invariance and continuity. The group q^a r^b is dense in the positive half-line. Nonzero homogeneous power-law tangents violate the signed capacity, while zero tangents alone would give cubic moment zero. This also proves a uniform positive lower bound by compactness as soon as m is fixed.

One can bound the constant in terms of a finite approximation by powers of q,r. For a stationary law put d(h)=||Z−Z_(exp h)||₃ as in HarmonicSignedMoment.md. Since 0≤Z≤18^(1/3), stationarity and Z_(exp h)≥e^(−h/3)Z for h≥0 give

    E|Z−Z_(exp h)| = 2E[(Z−Z_(exp h))_+] ≤ (2/3)18^(1/3)h,
    d(h)³ ≤ 12|h|.

Take κ=(m/2)^(1/3), 0<m≤18, K=ceil(40000/min(1,κ³)) and W=2^(K+2). With third moment at least m, Pr(Z≥κ)≥m/36. On this event it is impossible that |Z_j−Z|≤κ/(12W) for all integers 1≤j≤W: the unit-interval mass argument in HarmonicSignedMoment.md then gives at least κ³/3456 signed triple mass in (−2,3) on each of K disjoint shells, exceeding the common bound 10. Consequently, for at least one integer j≤W,

    d(log j) ≥ d_* = [κ/(12W)] [m/(36W)]^(1/3).

For every integer 1≤j≤W choose integers p_j,s_j approximating log j by p_j log q+s_j log r to within d_*³/96; density gives this finite set of choices. Write B=max(1,max_j(|p_j|+|s_j|)). Subadditivity and the universal continuity estimate give

    max(d(log q),d(log r)) ≥ d_*/(2B).

Thus one may take c(m,q,r)=(d_*/(2B))³ in the displayed limiting assertion. If m>18 there are no such bands. The Markov converse used for a positive fraction of deviating cutoffs follows from the uniform upper bound on both individual changes and the positive lower mean.

## Logarithmic increments down to arbitrary shrinking scales

Let positive integer B₃ sets A_j vary arbitrarily, let I_j=[log U_j,log V_j] with 1≤U_j<V_j and lengths L_j→∞, and choose any real h_j>0 tending to zero. Put W_j(t)=e^(−t/3) C_j(e^t), write E_j for the uniform average on I_j, and set D_j(t)=[W_j(t+h_j)−W_j(t)]/h_j. The following limits hold even when the shifts are much smaller than an integer lattice spacing in value coordinates:

    D_j + W_j/3 → 0 in E_j-probability,
    E_j |D_j| − (2/3) E_j W_j → 0.

If liminf E_j W_j³>0, then E_j |D_j|^p→∞ for every p>1. More generally the same divergence holds for E_j Φ(|D_j|) for every nonnegative increasing function Φ with Φ(y)/y→∞. These assertions use no uniform pointwise lower bound over the bands. They describe one-sided signed variation at real logarithmic cutoffs; the underlying data throughout are the exact integer counting functions.

To see the small-scale assertion, use the random measure μ_(A_j,X) with log X uniform on I_j. After a subsequence its distribution approaches a full-flow invariant law. Every limiting measure obeys the common signed capacity (including when A_j varies), because the proof on each fixed compact interval uses only the B₃ integer count. Every such invariant law is almost surely singular by the recurrence and signed-capacity argument in [UnconditionalStationaryTangents.md](UnconditionalStationaryTangents.md). Finite initial logarithmic intervals have probability tending to zero.

For any compactly convergent sequence of locally finite positive measures μ_j with singular limit μ, the ratio μ_j((r,r exp(h_j)])/h_j tends to zero in dr-measure on [1,2]. On [1,3] cover a compact portion of μ carrying all but δ mass by finitely many open intervals of total length <δ. The closed complement has μ_j-mass at most 2δ eventually. The r for which the test interval hits this cover occupy at most δ+O(s h_j), with s the number of covering intervals. For the residual measure one obtains an exceptional set of length at most O(δ/λ) directly by Fubini: every residual point y is counted for r in [y exp(−h_j),y), of length O(h_j), and Markov's inequality applies at threshold λ h_j. Let δ↓0. This also proves the assertion in dr/r-measure. Apply the sequential statement to the converging laws, for example by an almost surely convergent coupling on their compact metrizable measure space and bounded convergence for the fractions of exceptional r. Averaging over r∈[1,2] perturbs uniform log-band probabilities by at most O(1/L_j). Therefore the nonnegative quantities

    Y_j(t)=[W_j(t+h_j)−exp(−h_j/3)W_j(t)]/h_j

converge to zero in E_j-probability. Subtracting b_j W_j, with b_j=(1−exp(−h_j/3))/h_j→1/3, proves the first limit for D_j.

The negative part (−D_j)_+ is bounded by b_j W_j uniformly. Its difference from b_j W_j goes to zero in probability and hence in mean. Telescoping the two ends of I_j gives |E_j D_j|≤2 sup_j ||W_j||∞/L_j, independently of h_j. Thus E_j|D_j|=2 E_j(−D_j)_+ +o(1), proving the exact coefficient 2/3. In particular E_j(D_j)_+ = E_j W_j/3+o(1), even though (D_j)_+ tends to zero in probability. Positive lower cubic mean bounds E_j W_j below by a fixed positive constant, by the triple-count upper bound. The positive-part first moments on every fixed bounded range vanish, while their remaining first moments stay bounded below. The asserted superlinear divergence follows.

## Spectrum of a stationary positive-lower-density candidate

For a full-flow stationary law of tangents write Z(t)=exp(−t/3) μ([0,exp t]). Its bounded continuous paths define a second-order stationary real process. Let σ be its finite spectral measure, using the convention E[Z(0)Z(t)]=∫exp(i t ξ)dσ(ξ). If the law has positive probability of nonzero mass then

    ∫ |ξ|² dσ(ξ)=∞.

If it comes from a positive-lower-cubic-density integer B₃ set, it also obeys the endpoint bound

    ∫ |ξ|^(5/3) dσ(ξ)<∞.

For the lower regularity obstruction, on almost every stationary path the derivative is −Z(t)/3 for Lebesgue-almost every t by singularity; stationarity gives the same conclusion almost surely at t=0. The preceding one-sided variation argument now applies in the stationary probability space itself. In particular E|Z(h)−Z(0)|²/h²→∞ whenever E Z(0)>0. Every nonzero typical tangent charges [0,1], so the hypothesis suffices. Finite second spectral moment would bound this ratio by ∫ξ² dσ via |exp(i hξ)−1|≤h|ξ|.

For the upper endpoint, [StationaryTangents.md](StationaryTangents.md) proves finite expected 2/3-energy of μ restricted to any fixed compact J⊂(0,∞), assuming positive lower cubic density. Set J=[1,exp(5/4)] and write P_s=(μ restricted to J)²{|y−z|≤s}. For 0<h<1/4 stationarity and integration in t∈[0,1] give

    E|Z(h)−Z(0)|² ≤ C h² + C h E P_(Ch).

Indeed the smooth denominator change is O(h) uniformly. For the squared mass increment, each ordered pair y,z belongs to (exp t,exp(t+h)]² for a set of t of length at most h and only when |y−z|≤C h. Multiply by h^(−1−5/3) and integrate. The first term is integrable and Fubini bounds the second by a constant multiple of the expected 2/3-energy. For h≥1/4 boundedness suffices. Finally the elementary spectral identity

    ∫₀^∞ E|Z(h)−Z(0)|² dh/h^(1+α)
       = [∫₀^∞ 2(1−cos y) dy/y^(1+α)] ∫ |ξ|^α dσ(ξ),    0<α<2,

follows by Tonelli and scaling. Taking α=5/3 gives the claimed endpoint. This excludes mean-square differentiable counting profiles and quantitatively bounds their intermediate logarithmic roughness. The continuum arguments and the unrestricted root have no Lean certificate here.
