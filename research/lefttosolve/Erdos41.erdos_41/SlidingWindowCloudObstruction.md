# Arbitrarily thinned flat clouds have zero uniform mean on sliding scale windows

Suppose that an integer B₃ set A in the nonnegative integers has positive lower cubic density. Fix b>1, K≥0 and C≥1. For each integer n≥0 consider every modulus M=q³−1 in [bⁿ,bⁿ⁺¹) and every q-point set B of ordinary representatives in [0,M). Require the modulus of every nontrivial discrete Fourier coefficient of B to be at most C√q. Allow any integer translation 0≤T≤KM. Let θ_n be the maximum of |A∩(T+B)|/q over all these choices, with value zero when there are none. Then

    lim_(L→∞) sup_(m≥0) L⁻¹ Σ_(n=m)^(m+L−1) θ_n = 0.

In particular, for **every** fixed retained fraction η>0 the scale bins with θ_n≥η have upper Banach density zero. This rules out arbitrarily long logarithmic windows having any fixed positive proportion of qualifying bins. The scale windows may begin arbitrarily far apart. It includes unit-affine cyclic cubic Bose–Chowla clouds by their complete multiplicative character-sum estimate. No modular uniqueness assumption on the ambient clouds is used.

The previously established O(1) bound per power band in MesoscopicBins.md is sharper for retained fractions above one-half. The assertion here allows a retained fraction as small as desired, with a uniform o(L) count in every L-bin window. Neither result restricts how many parametrizations can describe the same occurrence within a single bin.

## How integer lifts give a closed obstruction

Put N=bⁿ and μ_N=N⁻¹ᐟ³ Σ_(a∈A) δ_(a/N). The two-sided cubic count bounds give compact vague orbit closure, and each weak accumulation point as N→∞ belongs to the tangent space in StationaryTangents.md. A cloud attaining θ_n≥η gives the submeasure

    ν_N = N⁻¹ᐟ³ Σ_(a∈A∩(T+B)) δ_(a/N) ≤ μ_N.

Its mass is bounded below by η because q≥M¹ᐟ³≥N¹ᐟ³. It is supported in the fixed compact interval [0,(K+1)b]. For any ordinary interval I in the scaled real axis, intersect its unscaled translate with [0,M). Integer rounding changes its length by at most two. The elementary cyclic Fourier interval estimate from SparseFlatClouds.md gives, uniformly in I and in all choices,

    ν_N(I) ≤ N⁻¹ᐟ³ [q(N|I|+2)/M + C√q (1+log M)]
           ≤ H|I| + o(1)

for a fixed finite H. Indeed M is between N and bN, so the error is O_(b,C)(N⁻¹ᐟ⁶(1+log N)). The upper bound uses the entire cloud and holds for *every* retention rule.

For any limiting subsequence of qualifying scales, compactness of ν_N gives, after further extraction, a submeasure ν≤μ of mass at least η on this fixed compact interval. Weak convergence on open intervals gives ν(I)≤H|I|. Thus ν is absolutely continuous, with density bounded by H. In particular every such limit μ belongs to the closed set E of measures admitting some ν with these properties. Closedness follows by extracting the submeasures again, using a continuous compactly supported cutoff equal to one on their common compact support to retain their mass.

## Why the bound is uniform over moving windows

The following argument works for any property E that is closed in the orbit closure, contains all limits of qualifying scales tending to infinity, and has zero measure under every invariant tangent law. If qualifying bins had positive upper Banach density, choose windows of lengths L_j→∞ having density at least δ>0. Average the point masses at μ_(bⁿ) over each entire window, and also form the subprobability average over its qualifying indices, both using weight 1/L_j. Extract weak limits Π and Λ on the compact orbit closure. Then Λ≤Π and Λ has mass at least δ. Finite initial scale indices have weight tending to zero, so Π lives on the tangent space. Translating a window by one index changes the full average against a continuous test function f by at most 2‖f‖∞/L_j. Thus Π is invariant under the normalized dilation S_b. Every limit of qualifying scales lies in E, so Λ is supported there. Consequently Π(E)≥δ. This contradicts the stated invariant-law hypothesis.

Every invariant law on the integer tangent space concentrates on singular measures by StationaryTangents.md. Therefore E as defined above has zero law. This proves the upper Banach density assertion. Since 0≤θ_n≤1, splitting any sliding-window average at η bounds it by η plus the proportion of qualifying bins. Sending L→∞ and then η↓0 proves the asserted bound on mean retained fraction.

## A second obstruction for concentrated templates

Fix 0<u<v, η>0 and H<∞. The same sliding-window conclusion applies to indices with a submeasure ν_N≤μ_N of mass at least η on [u,v] concentrated on sets of dimension at most 2/3 in the following uniform, finite-resolution sense. For each qualifying n, let its support F_n be contained in a compact set in [u,v]. At every dyadic resolution 2⁻ʲ down to a cutoff 2⁻ʲ⁽ⁿ⁾, assume that F_n is covered by at most H 2^(2j/3) intervals of length 2⁻ʲ. The cutoffs j(n) must tend to infinity along qualifying scales.

Along any qualifying subsequence, take limits of the submeasures and their compact supports in the Hausdorff metric. For each fixed j the limiting support admits a cover of the same cardinality with intervals of length at most 2·2⁻ʲ, by compactness of interval endpoints or by small thickening of the covers. Suppose ν is the limiting submeasure. Partition its support measurably according to such a cover. Cauchy–Schwarz shows that ν⊗ν places at least η²/(H 2^(2j/3)) mass on pairs of distance at most 2·2⁻ʲ for each j. Summing the dyadic layer bounds proves that its 2/3-energy is infinite. Every stationary tangent law instead has finite 2/3-energy on [u,v] almost surely by StationaryTangents.md.

For the moving-window proof take E to be the set of measures admitting a mass-η submeasure on [u,v] supported on a compact set coverable at every j by the stated number of closed intervals of length 2·2⁻ʲ. This is closed by compactness of the submeasures, their supports and each finite family of interval endpoints. The preceding divergence makes E null for every invariant law. Hence qualifying scales again have upper Banach density zero, including the endpoint exponent exactly 2/3.

These are necessary restrictions on possible positive-lower-density integer B₃ sets. A singular, higher-dimensional family of integer scaling limits is not excluded, and the argument does not prove the unrestricted cubic deadline conjecture.
