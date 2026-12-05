# Distant annular blocks of a critical B3 tangent fail lower ψ-mixing

Suppose an unrestricted integer B3 set has positive lower cubic density, and let Π be a probability law on its scaling tangents invariant under every positive normalized dilation S_t μ(E)=t^(−1/3)μ(tE). Such a law exists under this hypothesis: average point masses on the compact tangent space along 0≤s≤L under S_(exp s) and take a weak subsequential limit as L tends to infinity. The boundary terms for any fixed time translation have weight tending to zero.

Choose the fixed high shell J=(1,2). Let λ_J(μ) be the distribution of positive differences z−x with x,z∈J, counted with measure μ(dx)μ(dz). For the low shell I_k=(2^(−k),2^(1−k)), compare its measure μ restricted to I_k to the high-block difference measure λ_J. For arbitrarily large integers k, the following two limits differ:

- With both blocks from the **same** sampled tangent, the expected mass of pairs |y−(z−x)|<ε, divided by ε, tends to zero.
- With the low and high blocks independently drawn from their **unchanged** marginal laws, the same expected mass divided by ε has a strictly positive lower limit.

Consequently at arbitrarily large separations the joint law of the shell restrictions fails to dominate c times the product of the marginals for **every** c>0. In the terminology of mixing coefficients its one-sided lower coefficient ψ′, the infimum of P(B∩C)/(P(B)P(C)) over positive-probability events B,C in the two shell sigma fields, is zero at these separations. In particular a finite-range independent or ψ-mixing scale process cannot be the full-dilation stationary law of a counterexample.

## The annealed low marginal

Compact tangent bounds and full dilation invariance give

    E_Π μ([0,t]) = t^(1/3) E_Π μ([0,1]),

with positive finite constant. Thus E_Π μ(dy)=a y^(−2/3)dy on the positive axis for some a>0. This statement concerns the average measure; almost every individual stationary tangent is singular by StationaryTangents.md.

The high marginal has nonzero mass with positive probability since Eμ(J)>0. Every realization is nonatomic by the tangent signed-capacity bound. Whenever μ(J)>0 and δ>0, some subinterval of J of length less than δ has positive mass. Choosing two points in that interval shows λ_J((0,δ))>0: the product diagonal has measure zero and the two orderings have equal mass. Also λ_J has no atoms at any positive difference, by integrating μ({x+h})=0 over x. Hence its average λ̄_J has positive mass on I_k for arbitrarily large k. Choose any such k and write I=I_k.

## Comparing the two couplings

By the integrable critical cross-energy from StationaryTangents.md, under the actual coupling

    E ∫_{y∈I,h>0} |y−h|^(−1) μ(dy) λ_J(dh) < ∞.

That theorem applies because y is bounded away from zero and x,z lie in one compact interval. One can take a dilation base greater than 2 or subdivide I into strictly shorter multiplicative intervals. On |y−h|<ε the normalized indicator 1/ε is bounded by |y−h|^(−1), and the latter is integrable, including exclusion of the diagonal. Dominated convergence gives the stated zero actual limit.

For independently sampled blocks, the same normalized expectation equals

    ∫ [ε^(−1) ∫_{I∩(h−ε,h+ε)} a y^(−2/3)dy] λ̄_J(dh).

For h in the open interval I, the bracket tends to 2a h^(−2/3). Fatou's lemma gives a lower limit at least 2a∫_I h^(−2/3) λ̄_J(dh)>0. A positive measure domination between joint and independent couplings would give the same domination for every nonnegative overlap functional, contradicting the two limits. The rectangular lower mixing formulation is equivalent: nonnegative domination on all rectangles extends to finite disjoint unions, then by a monotone-class argument to their product sigma field. The rescalings needed to record both blocks on the unit shell are deterministic and invertible and leave their sigma fields unchanged.

There is also a conditional statement valid for each bounded I away from zero. Given the high shell, the conditional expected low-shell measure has finite critical cross-energy with λ_J almost surely, by conditional Tonelli. In particular these two measures are mutually singular: any shared nonzero submeasure would have infinite 1-energy on the real line, as follows by dividing a bounded interval into n equal parts and summing the resulting lower bounds across dyadic n. This does not require the high difference measure itself to be absolutely continuous.

The obstruction applies to every hypothesized positive-lower-density integer B3 set through its stationary tangent laws. Long-range dependent singular scale laws remain possible under this argument, so it supplies an unrestricted necessary condition and does not settle the root theorem.
