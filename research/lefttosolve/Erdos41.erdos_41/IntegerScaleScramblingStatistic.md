# A signed near-collision statistic on actual integer scales

Suppose A⊂N is an integer B₃ set of positive lower cubic density. Let J⊂(0,∞) be a fixed compact interval of positive length. For a fine bound 0<r≤1 and cutoff L≥2 define the following nonnegative **finite sum over actual integers**:

    U_(r,L)(R,S)=(R S²)^(−1/3)
      ∑_{a∈A, 0<a/R<r} ∑_{b,c∈A, b/S,c/S∈J}
        min(L, 1/|a/R+b/S−c/S|).

At zero the summand is L. Real positive cutoffs R,S are permitted. Sample them log-uniformly from [1,X], using density dR/(R log X). The expectation with R=S uses one sampled scale; independent sampling uses two. There are positive constants C_J,c_J depending on A and J for which, for all sufficiently small r,

    limsup_(X→∞) E U_(r,L)(R,R) ≤ C_J,
    liminf_(X→∞) E U_(r,L)(R,S) ≥ c_J r^(1/3) log⁺(c_J r^(3/2)L).

Here log⁺(u)=max(0,log u). Both conclusions concern all large scale averages, without selecting a subsequence or assuming convergence of the original cubic counting quotient. In particular for fixed r the independent average can exceed any prescribed multiple of the same-scale upper bound by increasing L. The cutoff is held fixed when taking X→∞.

Along any convergent log-scale ensemble with flow-invariant limiting law Π the independent statistic has a more precise coefficient:

    lim_(L→∞) lim_(X→∞ along the ensemble) E U_(r,L)(R,S) / log L
      = κ_r
      = (2c/3) E_Π∫_{0<z−y<r}(z−y)^(−2/3) d(μ|J)(y)d(μ|J)(z).

Here c=E_Π μ([0,1])>0. For each such ensemble κ_r→0 and κ_r/r^(1/3)→∞ as r↓0. The exact integer formula tests the difference between having all three sites at their true common scale and independently selecting the scale of the fine site.

## Passing from the finite sum to stationary laws

Put μ_R=R^(−1/3)∑_(a∈A)δ_(a/R). The finite sum is exactly the three-variable integral with respect to μ_R on (0,r) and μ_S twice on J. The empirical distribution of μ_R for log-uniform R∈[1,X] has subsequential weak limits, all supported on the compact tangent family and invariant under every dilation S_b. This follows from compactness of the measures on compact windows and a log-interval endpoint error O(|log b|/log X). Typical limits are atomless at each endpoint, including zero, by stationary signed capacity. Therefore for fixed L the bounded continuous clamped kernel, with those interval restrictions, passes to the limit. Compact masses are uniformly bounded and product vague convergence on compact windows applies. Independent empirical scales give the product law, since products of weakly convergent probability measures converge. Every sequence X→∞ has such a further subsequence.

For a common-scale realization, the stationary critical cross-energy bound from [StationaryTangents.md](StationaryTangents.md) controls the expectation of the untruncated integral by C_J. Its bound is uniform over invariant laws: use finitely many fundamental shells covering the outer variable in J, apply the annealed signed capacity inequality there, and use compact-mass bounds away from the singularity. Enlarging the fine window to [0,1] covers every r≤1. This proves the full limsup. Diagonal terms present in the actual integer sum cause no problem because L is fixed in this passage.

## Computing the independent coefficient

Flow invariance gives Eμ([0,x])=c x^(1/3), so the independent fine marginal equals (c/3)x^(−2/3)dx on (0,∞). The constants bounding the original counting quotient bound c above and away from zero uniformly in Π. Let H be the annealed distribution of s=z−y for the two outer coordinates in J. It has no atoms: each μ|J is atomless and so is the fixed-difference pushforward of its product. The uniform annealed endpoint energy implies

    ∫ |s|^(−2/3) dH(s) ≤ M_J.

The limiting independent expectation at cutoff L is exactly (c/3)∫K_L(s)dH(s), with

    K_L(s)=∫_0^r x^(−2/3) min(L,|x−s|^(−1)) dx.

For s∈(0,r) one has K_L(s)/log L→2s^(−2/3) by continuity of the weight near s and integration over both sides of the pole. For s<0 or s>r the quotient tends to zero. The endpoints have zero H-mass. For L≥2 and s≠0 in the bounded outer difference range, K_L(s)/log L≤C_J|s|^(−2/3) uniformly for r≤1. In the case s>0, split into x<s/2, s/2≤x≤2s, and x>2s. The first and last portions are at most C s^(−2/3), and the middle is at most C s^(−2/3)(1+log L) on a bounded window. For s<0, integrate x^(−2/3)/(x+|s|) directly. Dominated convergence yields the formula for κ_r; its convergence to zero follows again from finite critical energy.

For almost every μ the restriction λ=μ|J is singular with respect to Lebesgue measure. For λ-almost every y with λ nonzero, λ((y−r,y+r))/r→∞: this is the differentiation theorem applied to Lebesgue measure relative to λ, using their mutual singularity. Hence λ²{0<z−y<r}/r→∞ by Fatou and symmetry. The event λ(J)>0 has positive Π-probability because its expected mass is c times a positive difference of cube roots. A second application of Fatou gives H((0,r))/r→∞. Since κ_r≥(2c/3)r^(−2/3)H((0,r)), the stated stronger lower asymptotic follows.

## A lower bound uniform over all scale ensembles

For any Π, interval partition and Cauchy–Schwarz give H((0,r/2))≥c'_J r. Indeed λ has no atoms and the squared masses of O_J(1/r) intervals of diameter <r/2 sum to at least a constant times r λ(J)²; average over Π and use the uniformly positive mean λ(J). On the other hand H((0,δ))≤M_J δ^(2/3). Choose δ=c''_J r^(3/2) with sufficiently small c''_J. Then H([δ,r/2])≥c'''_J r for all sufficiently small r, uniformly over the invariant law.

For s∈[δ,r/2], integrate the kernel on [s−δ/2,s+δ/2]⊂(0,r). The density weight is at least r^(−2/3), and the remaining integral bounds below a constant times log⁺(Lδ/2). The independent expectation is consequently at least c_J r^(1/3)log⁺(c_J r^(3/2)L) after adjusting constants. Since every convergent subsequence has the same lower bound, it holds for the full liminf in X.

This provides a scale-sensitive discrete sampling consequence of the unrestricted counterexample assumptions. Like the stronger joint-law obstruction in [StationaryRatioProjectionDependence.md](StationaryRatioProjectionDependence.md) and its [quantitative dependence rate](StationaryShellDependenceRate.md), it leaves open the possibility that the actual integer set has the required correlations. No kernel formalization of this analytic argument is claimed.
