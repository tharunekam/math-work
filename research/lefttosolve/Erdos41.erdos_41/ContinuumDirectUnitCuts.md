# The continuum signed-density bound already permits direct multi-cut carries

Let μ be a finite positive measure of bounded support, of mass M, with

    μ*μ*μ̃ ≤ K dx,    μ̃(E)=μ(−E).

It is atomless, since any atom would give its signed triple convolution an atom. Give four disjoint measurable roles fixed positive μ-mass. Sample one site from each independently, write S for their physical sum, and record their counts M_j above chosen rank quantiles of μ. Then the continuum versions of the direct unit changes, exact-fibre conditional dispersion, and bounded-congestion matching in RainbowDirectUnitCuts.md all hold. The constants depend only on K, mass bounds, support diameter, role masses and the fixed number k of cuts. This applies to restricted blocks of the signed Salem shell model in CriticalSignedConvolutionModel.md. The actual multiplicities on a single integer lattice point in the finite theorem have a different meaning; here the comparison measure is disintegrated exactly over its common physical sum.

## Analytic bounds for the three anchor roles

With σ=μ*μ*μ̃ one has

    ||μ*μ||₂² ≤ KM,     ||μ*μ*μ||₂² = ||σ||₂² ≤ KM³,
    ||μ*μ*μ*μ||∞ ≤ KM.

Indeed σ*μ̃ has density at most KM. Test at zero against a Gaussian approximate identity: Fourier inversion and monotone convergence give ∫|μ̂|⁴≤KM. Thus μ*μ has an L² density. The unsigned and signed triple transforms have the same modulus, so Plancherel gives the middle bound. Finally convolve the two L² pair densities. These arguments also apply to each smaller positive restricted convolution by domination. In particular any two chosen role measures have an absolutely continuous convolution.

Fix all k−1 cuts other than a variable one and split ranks into boundedly many intervals as in RainbowDirectUnitCuts.md. The divisions are according to μ-mass. For each target interval and designated changing role choose fixed positive subcohorts for the other three roles, outside that interval, one within a single interval of constant profile per role. The mass of each subcohort is uniformly positive. Their threefold convolution has density τ dominated by the unsigned triple density, hence uniformly bounded in L² and with uniformly positive L¹ norm. Since its support length is bounded, there are constants λ,c₀>0 and a measurable set T of length at least c₀ on which τ≥λ. To see this, take λ smaller than half the mass divided by a support-length bound, and apply Cauchy–Schwarz on {τ≥λ}.

For driver sites a,a', put g(a,a')=|(T+a)∩(T+a')|. It is continuous by L² translation continuity. Boundedness of the common ambient interval and the lower bound on |T| imply that the graph g≥c₁ has uniformly bounded independence number for some c₁>0, by summing pair intersections exactly as in the finite theorem.

## Positive comparison mass and the conditional phase test

For all but O(ε) of the variable cut ranks (rank measured by μ), the product of the two driver submeasures gives mass ≳ε² to crossing pairs with g≥c₁. This is the continuum form of the ordered graph argument: choose K−1 deficient cuts with enough rank mass between and beyond them if their bad mass were large, and sample one point independently in each interval. The pair measure bound gives a positive chance that no two sampled points are adjacent. Take the finite union over target intervals and driver roles and then over the choices of tested coordinate, giving an O(ε) exceptional k-tuple measure.

For any good driver pair the intersection of the two translates has length at least c₁. On it the two separate conditional triple densities at t−a and t−a' have product ≥λ². Thus the exact-fibre pair measure integrated in t and the two driver roles has mass ≳ε² with mark discrepancy exactly one in the chosen coordinate and zero in the other k−1. Conditional triple assignments on the two sides can be sampled independently at their two specified sums. They have no common sites almost surely: for almost every anchor total, any one anchor coordinate has a conditional distribution absolutely continuous with respect to its original diffuse role measure. This follows by integrating the density of the remaining pair sum against that role measure. The same-role drivers are distinct because they lie on opposite sides of the cut.

The density of all four-role sums is bounded by KM before normalization. The conditional variance identity can therefore divide by this density in the same way as dividing by the physical word-fibre size in the discrete proof. For unit-mass normalized independent role sampling and every good tuple this yields

    E Var(u·M | S) ≥ c ε² ∑ u_i²,
    1−E |E(exp(i θ·M) | S)|² ≥ c ε² ∑ |1−exp(i θ_i)|².

The discrepancy is supported on exact equal physical sums. No positive-width smoothing error is used.

## Bounded-congestion plans of mass proportional to ε

For all but O(ε) cut mass one can couple a submass ≳ε of the driver role across the cut on pairs with g≥c₁, with both marginals dominated by that role measure. Here is a compactness proof of the continuous matching step. In each nonatomic rank interval for a fixed driver role take the midpoint quantiles of N equal-mass pieces. These empirical measures converge weakly on the compact physical block. The finite matching part of the ordered graph estimate applies to the sampled points; choose its matching threshold proportional to Nε divided by the driver interval's mass. Intervals of driver mass O(ε) may be discarded within the allowed loss. Every resulting matching gives a subcoupling with marginals dominated by the empirical measure and mass ≳ε. Along N tending to infinity a matched subsequence at cuts converging to a fixed physical threshold has a weak limit: the support condition is closed by continuity of g, the limiting marginals are dominated by the diffuse driver measure, and no mass can lie on the threshold boundary. Use the quantile parameter uniformly on the driver interval; its monotone quantile function is continuous there almost everywhere. If a limiting cut has no such plan, its approximating cuts must therefore be poor eventually. Fatou bounds the rank mass of these limiting cuts by the finite O(ε) loss. This argument does not need a measurable integral perfect-matching theorem.

Given a driver pair in the plan, take t uniformly in its overlap and choose independently the two conditional anchor words as above. Each individual anchor marginal of this construction is bounded by C times its original role measure, uniformly in the driver pair. For an anchor event E, replace Lebesgue dt by τ(t−a)dt/λ on the overlap and integrate its conditional probability. Before dividing by the overlap length, this is at most μ_role(E)M²/λ; the opposite side has the same estimate. The resulting equal-sum comparison plan has mass ≳ε and bounded total site congestion. Plans for the k coordinate directions can be added and scaled by a k-dependent constant so that their aggregate site marginal is dominated by μ. A countable list of previously used sites costs zero mass, so there are countably many genuinely site-disjoint examples as well.

For a global measure and a block of mass m and diameter O(m³), restrict its measure, divide masses by m and rescale lengths by m³. The signed-density cap is preserved under this critical normalization; all constants above are uniform on such blocks when their original role fractions are bounded below. A fixed sharp shell transition can still be an exceptional cut. The bounded signed density alone therefore supplies all the cross-scale conclusions here in their measure-valued interpretation. A contradiction for an actual integer row must also use information not retained by these continuum inequalities.
