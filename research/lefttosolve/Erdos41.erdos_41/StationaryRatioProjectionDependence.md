# Ratio projections and cross-scale dependence of unrestricted integer B₃ tangents

Suppose an infinite positive-integer B₃ set has positive lower cubic density. Let K denote its vague tangent family as in [StationaryTangents.md](StationaryTangents.md). Write S_b μ(E)=b^(−1/3)μ(bE), and let Π be **any probability law on K invariant under every positive dilation**. Such laws exist by Cesàro averaging the continuous log-scale flow on compact K. The mean cumulative mass is E μ([0,x])=c x^(1/3), with c>0 from the lower-density assumption. Thus every open interval of positive length in (0,∞) has positive expected mass.

Fix a compact interval J of positive length in (0,∞). Put I_k=(2^(−k−1),2^(−k)) for k≥0 and define the deterministic index set

    D_J={k : E [ (μ|J)²{(y,z): z−y∈I_k} ] > 0}.

Write G_J(N)=|D_J∩{0,…,N−1}|. Then:

1. Every compactly supported triple α,β,γ of positive-shell restrictions of typical tangents, sampled jointly or independently, has an **absolutely continuous** ratio law (x,z,y)↦(z−y)/x under α⊗β⊗γ, provided x stays bounded away from zero. In a single realization the restricted ratio law Λ at the distinguished multiplier 1 satisfies ∫|u−1|^(−1)dΛ(u)<∞. In particular Λ((1−δ,1+δ))=o(δ).
2. At each k∈D_J, let P_k be the actual joint law of (μ|I_k,μ|J), and Q_k the product of its two marginal laws. There is an explicit measurable event E_k with P_k(E_k)=0 and Q_k(E_k)>0. Thus **Q_k is not absolutely continuous with respect to P_k**. This asserts existence of a zero-versus-positive event, not mutual singularity of the full laws.
3. The number of such separations obeys the endpoint constraint ∑_(N≥1) 2^(2N/3−G_J(N))<∞. In particular G_J(N)−2N/3→+∞ and D_J has lower density at least 2/3. For every n the two whole observations μ|(0,2^(−n)) and μ|J also have a product-law-positive, joint-law-null event. Arbitrarily separated shell observations therefore cannot have a joint law dominating their independent product, even with a domination constant depending on the separation.

The argument uses the exact integer B₃ hypothesis through the previously established signed capacity and its stationary critical-energy consequences. It does not assume that the original sequence or any single tangent measure has a self-similar formula.

## The endpoint ratio projection

We use the following general real-variable lemma. If three finite measures α,β,γ on compact real intervals have finite s-energy for s=2/3 and the support of α is bounded away from zero, the distribution of (z−y)/x with respect to α(dx)β(dz)γ(dy) is absolutely continuous with respect to Lebesgue measure. This is an endpoint energy assertion, without a strict dimension inequality.

The product α⊗β has finite 4/3-energy: bound (|x−x'|²+|z−z'|²)^(−2/3) by a constant times |x−x'|^(−2/3)|z−z'|^(−2/3) and apply Tonelli. The coordinate map (x,z)↦(1/x,z/x) is bi-Lipschitz on the compact rectangular support, so its planar pushforward η has finite 4/3-energy. With y fixed, the desired ratio is the linear projection (u,v)↦v−yu.

Here are the details of the averaged projection estimate. Decompose γ into countably many restrictions with a uniform t-Frostman ball estimate, t=2/3. Indeed the potential ∫|y−y'|^(−t)dγ(y') is finite γ-a.e., and its bounded level sets give γ_m(B)≤C_m diam(B)^t (center the slightly enlarged ball on a point of that level set). On a bounded y-interval the map y↦ω=(−y,1)/sqrt(1+y²) is bi-Lipschitz onto an arc. The resulting measure σ on directions is t-Frostman. Integrate one-dimensional Lebesgue measure on every line through the origin in directions ω against σ, calling the resulting measure L. If |ζ|≥2R, then

    L(B(ζ,R)) ≤ C R^(1+t)|ζ|^(−t).

Only directions in arcs of angular size O(R/|ζ|), or their antipodes, can intersect the ball, and the chord length is at most 2R. At every center the elementary bound 2R σ(S¹) also holds. Consequently for any nonnegative rapidly decreasing kernel κ one has (κ*L)(ζ)≤Cκ(1+|ζ|)^(−t). This follows by splitting distances dyadically at R=1 and R=|ζ|/2 and applying the two ball bounds.

Choose a compactly supported smooth cutoff equal to one on supp η. The identity obtained by multiplying η by this cutoff and weighted Cauchy–Schwarz give |η̂|²≤C(|η̂|²*κ) for a nonnegative rapidly decreasing κ (take the absolute Fourier transform of the cutoff). It follows that

    ∫∫ |η̂(rω)|² dr dσ(ω)
      ≤ C∫ |η̂(ζ)|²(1+|ζ|)^(−t) dζ < ∞.

The last inequality is precisely the planar Fourier energy estimate at exponent 2−t=4/3, with bounded frequencies handled by finiteness of η. For σ-a.e. ω the projected finite measure has square-integrable Fourier transform and hence an L² density by Plancherel. The fixed-y map differs only by a bounded nonzero normalization of the direction. Combining the countably many γ restrictions, then integrating the absolutely continuous pinned projections over y, proves the ratio lemma. Standard Fourier energy and projection background can be found in [Mattila, Fourier Analysis and Hausdorff Dimension, Chapter 3](https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/0/26656/files/2020/09/Mattila_Chapter-3.pdf).

By the critical pair-energy theorem in StationaryTangents, almost every μ simultaneously has finite 2/3-energy on all compact positive intervals. The ratio lemma therefore applies to every choice of three restrictions from the full-measure collection. For three restrictions from the same μ, the cited stationary cross-energy theorem also gives finite ∫|x+y−z|^(−1) on compact windows with y away from zero. Since x is bounded above and below on the current domain, division by x transfers this to the stated critical potential at u=1. The o(δ) assertion follows by domination by δ times the integral of the kernel restricted to |u−1|<δ, which tends to zero.

## A product-law-positive event forbidden in the actual sequence

For measures ξ on I_k and η on J define the event

    E_k = { ∫ |x+y−z|^(−1) dξ(x)dη(y)dη(z) = +∞ }.

The nonnegative extended integral is measurable, for instance by truncation of its kernel. The same-realization cross-energy theorem gives P_k(E_k)=0.

Fix k∈D_J. By countable rational localization, choose two disjoint compact subintervals J_1,J_2 of J with every difference in J_2−J_1 lying in a compact subinterval [u,v] strictly inside I_k, and such that ν(J_1)ν(J_2)>0 with positive probability for ν∼Π. Endpoints of J carry no mass. Choose another compact interval K_0=[a,b]⊂(0,∞) with b/a sufficiently close to 1 that [ua/b,vb/a]⊂I_k. Its α-mass is positive with positive probability for an independent α∼Π. Thus with positive product probability all three restricted masses are positive and their 2/3-energies finite.

For each such pair (α,ν), apply the ratio lemma to α|K_0,ν|J_2,ν|J_1. Its nonzero absolutely continuous distribution is supported on [u/b,v/a]. For Lebesgue-positive many s in this compact positive interval the density of that distribution is positive at a Lebesgue point. At each such s its 1/|s−w| potential diverges, as follows by layer cake from a linear lower bound for the mass of every sufficiently small centered interval. Consequently

    ∫ |s x+y−z|^(−1) d(α|K_0)(x)d(ν|J_1)(y)d(ν|J_2)(z) = +∞.

The factor 1/x is bounded below on K_0. All scaled locations sx lie in [ua/b,vb/a]⊂I_k. Thus the event E_k occurs for the two observations from S_(1/s)α and ν; the harmless normalization of the first measure is s^(1/3).

Integrating this positive-measure set of scalings first over each good independent pair and then using Tonelli proves that the independent-pair probability of E_k is positive for some s. By flow invariance and independence of α and ν that probability is exactly Q_k(E_k) for **every** s. This proves the product-law assertion. Continuous dilation invariance is used for this final relative scaling of independent samples. Invariance under one discrete dilation alone does not imply that step.

## How frequently the obstruction occurs

Choose a typical ν with ν(J)>0. Simultaneously for every k outside D_J, its restricted pair measure assigns no positive differences to I_k. Take an infinite independent dense sample in the support of λ=ν|J from λ normalized to probability. Almost surely no pair of sample points has difference in an unoccupied band, and no pair has a distance exactly equal to any dyadic boundary, since λ has no atoms. Fix such a realization. Let P(r) be the largest size of an r-separated subset of this sample. It is a finite positive integer for r>0. A maximal separated set covers supp λ by closed r-balls, by density.

Sorting an r-separated collection and keeping alternate points gives a 2r-separated set, so P(r)≤2P(2r). If (r,2r) is unoccupied at a dyadic step, all r-separated sample points are already 2r-separated and P(r)=P(2r). Hence

    P(2^(−N)) ≤ P(1) 2^G_J(N).

Partition supp λ using a covering by P(2^(−N)) balls of radius 2^(−N). Cauchy–Schwarz on the masses of the disjointified pieces gives

    (λ⊗λ){|y−z|≤2^(1−N)} ≥ λ(J)²/P(2^(−N)).

Finiteness of I_(2/3)(λ) implies that ∑_(N≥1)2^(2N/3)(λ⊗λ){|y−z|≤2^(1−N)} converges: sum the geometric series inside the energy integral. Combining these inequalities proves the summability constraint on G_J. For any n choose k≥n in D_J; restricting the entire fine tail to that one band pulls E_k back to the required event for the tail.

An independent sequence of full shell observations or a uniformly minorized finite-memory law at large separation cannot describe these flow-invariant tangents. The result permits dependent singular shell laws and does not close the unrestricted root. This is a mathematical derivation from the earlier critical-energy result, without a new kernel-checked proof of the analytic statements.
