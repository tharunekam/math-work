# Equidistribution of the actual rank-dependent residues aⱼ modulo j²

Let a₁<a₂<… be any finite or infinite ordinary B₃ integer row of positive sites and let Pⱼ=aⱼ/j³. No global cubic cap is assumed. For every nonzero real α and continuous f compactly supported in (0,∞),
```
[log(N/M)]^(−1) Σ_{M<j≤N} j⁻¹ f(Pⱼ) exp(2πi α aⱼ/j²) → 0
```
uniformly over the rows and rank intervals with N/M→∞. Equivalently, for every harmonic moving subsequential distribution of finite prices and phases, the phase {α aⱼ/j²} is conditionally Haar uniform at almost every finite price. In particular this gives equidistribution of the integers aⱼ reduced modulo the *actual changing integer modulus* j² at relative scale. It makes no assumption that the price distribution has a unique limit.

For fixed bounded price interval I⊂(0,∞) and arc J⊂ℝ/ℤ, the harmonic moving average of
```
1_{Pⱼ∈I} [1_{{aⱼ/j²}∈J}−|J|]
```
tends to zero, including if the interval endpoints move within a fixed positive compact set. In particular, ranks in a finite price band for which aⱼ/j² lies within a shrinking distance of an integer have vanishing upper harmonic density. More generally for finitely many real coefficients α₁,…,α_s, the vector of fractional parts has conditional Haar law on the closed subtorus which is the closure of t↦t(α₁,…,α_s) modulo one. This is the full torus when the real coefficients have no nontrivial integer linear relation.

## Sparse large positive slopes without a global cap

Fix a compact price range [c,C] inside (0,∞) and ε>0. The ranks there with aⱼ₊₁−aⱼ≥εj² have vanishing moving harmonic proportion. Indeed the corresponding selected actual sites x=aⱼ have their next selected site at distance at least ε C^(−2/3)x^(2/3), because the full row already has a gap that long after x. In every physical compact region [uT,vT], the selected points are separated by a constant times T^(2/3). After scaling physical coordinates by T and masses by T^(−1/3), every limiting selected counting measure is thus locally absolutely continuous on (0,∞), with density bounded on each such compact interval. The universal counting estimate controls the origin. The uncapped stationary signed-energy exclusion in *SmoothCubicHostLogarithmicExclusion.md* forces vanishing physical logarithmic weighted mean. On this price range 1/j is comparable to aⱼ^(−1/3), and the relevant physical window has logarithmic length at most 3log(N/M)+O(1). This proves the stated rank assertion, uniformly even for different rows in each window.

Consequently at all but a vanishing harmonic proportion of ranks in each fixed finite price band one has, in the sense of convergence in harmonic probability,
```
Pⱼ₊₁−Pⱼ → 0,    aⱼ₊₁/(j+1)² − aⱼ/j² + 2Pⱼ → 0 .
```
The second identity follows by expansion of (1+1/j)⁻² and aⱼ₊₁−aⱼ=o(j²) in that band. In using compactly supported tests one may broaden the band slightly: a one-step entry from a much larger price is impossible for large j by aⱼ₊₁≥aⱼ, and a large upward entrance from smaller finite prices is covered by the same sparse-slope estimate. The universal positive lower price bound for large j follows from the elementary triple count. Shifting j by a fixed integer changes bounded harmonic window averages by o(1) as the window ratio tends to infinity.

## Stationary circle rotations and fixed rank blocks

Pass to a harmonic limit law on compactified price and torus phases. On its finite part, the preceding display and shift invariance of harmonic averages show invariance under
```
(P,θ) ↦ (P, θ−2P α).
```
For one real α≠0 the set of finite P where 2αP is rational is countable. The finite price marginal is absolutely continuous by *UncappedRankPriceContinuity.md*, so these prices have zero mass. Disintegrating over P gives an invariant probability for an irrational circle rotation almost everywhere on the finite part, hence Haar. Equivalently each nonconstant conditional Fourier coefficient equals itself times exp(−4πi kαP) and must vanish. For the vector version the same proof uses integer characters h: when h·α≠0 the exceptional P remain countable; when h·α=0 the character is already one on every sampled vector. These are exactly the Fourier coefficients of Haar on the asserted subtorus. Continuous compact price tests, approximations to arcs and absolute continuity at price endpoints yield the uniform claims by subsequence compactness.

For a fixed finite collection of integer numerator and denominator shifts h,k, the finite-price block has the more specific conditional law
```
{aⱼ₊ₕ/(j+k)²}  ⇒  Θ−2kP   (mod 1),    Θ Haar independent of P .
```
Indeed a fixed sum of the adjacent normalized gaps is o(j²) in harmonic probability at finite prices, as follows by iterating the one-step estimate over a slightly enlarged band and ignoring its negligible exceptions. The denominator contributes −2kP by expansion. For negative shifts the same argument uses shift invariance; large upward steps from smaller prices are still negligible. More generally denominators c j²+δj+o(j) with c>0 give (1/c)aⱼ/j²−δP/c²+o(1), including integer roundings, so the stated subtorus criterion describes simultaneous such phases.

For the integer sequence bⱼ=⌊aⱼ/j²⌋ this determines its consecutive increments explicitly at finite prices. The block bⱼ₊ₖ−bⱼ has the conditional law ⌊Θ−2kP⌋ for all fixed k simultaneously. Boundaries have zero conditional mass by uniformity of Θ. Thus for one step the decrease is ⌊2P⌋ or ⌈2P⌉ with respective probabilities 1−{2P} and {2P}. This is the local rounding of a line of slope −2P in the moving integral quotients. The argument supplies a phase constraint on hypothetical cubically bounded B₃ rows; an independent contradiction to their existence remains open.
