# Continuing Erdős 66

The registered problem asks whether one set A of nonnegative integers has ordered counts r_A(n)∼c log n at every sufficiently large integer, for some c>0. The research below supplies partial results. The upstream path is proofs/Erdos66.erdos_66.lean. A full root proof and official checker receipt are still outstanding.

## December 7 results

The [all-amplitudes equivalence](all-amplitudes-exact-profile.md) covers the entire registered H2 hypothesis. For every positive coefficient c, a shifted harmonic sequence has an exact fractional convolution square root and the same asymptotic mass profile as the prescribed H2 weight with a=√(c/π). The [four-theorem Lean 4.36 receipt](verification/fractional-family-lean4web-436.json) covers the two general existence and uniqueness declarations, the logarithmic target, and the parameterized shifted harmonic family. The asymptotic matching and the two-sided transfer are ordinary mathematical proofs. A proof that a suitable binary rounding exists at all integers remains outstanding.

The [exact logarithmic weights](exact-fractional-profile.md) and the prescribed H2 weights at their matched amplitude yield [equivalent binary rounding problems](fractional-rounding-transfer.md). Each representation count changes by at most O(log n/log log n) in the transfer. A [second-order coefficient comparison](fractional-coefficient-asymptotics.md) shows why the prefix correction requires changing the set. The [Lean proof of existence, uniqueness and the log₂(n+2) specialization](formal/registered/FractionalLogProfile.lean) has a [clean Lean 4.36.0 kernel receipt](verification/fractional-log-profile-lean4web-436.json). The [pinned Lean 4.33.1 walk and progression receipt](verification/two-stock-lean4web-4331.json) records a separate stock check.

One [748-summand binary certificate](balanced-prefix.md) meets the count band, the strict unit prefix-discrepancy bound and a pointwise square-root bound on the centered quadratic convolution through 32,891. Freezing its 32,767 prefix forces the first unavoidable violation at 32,892. The [stratified excursion calculation](stratified-excursion-spectrum.md) identifies two-sided logarithmic spikes for almost every independent choice across the mass strata.

For the prescribed weight in the registered H2, [the stratified construction](stratified-quadratic-rounding.md) supplies one set with a bounded discrepancy on every prefix and sublogarithmic quadratic error in mean square along every long arithmetic progression. [An exact fractional convolution square root](exact-fractional-profile.md) gives a separate constructive option. The [wider-band integer witness](wider-band-prefix.md) reaches 65,634 and explains the forced failure at the next integer when its 65,632 prefix is fixed.

For each c>0, one independent set satisfies a mean-square logarithmic asymptotic on all long arithmetic progressions, uniformly in both their starting point and common difference, even when both vary with length. [The progression proof](progression-window-energy.md) builds on [the every-interval local energy estimate](local-window-energy.md). [Its prefix energy](random-prefix-energy.md) has asymptotic normalized constant exactly two. [Its pointwise cluster set](random-excursion-spectrum.md) includes values on both sides of c. [The all-scale edit bound](every-scale-random-edits.md) shows that producing any pointwise witness would require changing a positive proportion of its summands on every sufficiently large prefix. Erdős's 1956 paper already records that a random witness almost surely fails to converge pointwise.

The [strict mean-square obstruction](strict-square-root-obstruction.md) is unconditional for all sets and constants c>0. It excludes the precise square-root band in the old finite search, even with different prefixes at different horizons. [The finite bound](explicit-band-cutoff.md) proves failure by every integer horizon H≥exp(10^40). The feasible prefix through 9,864 remains certified. [The nearby-oscillation consequence](nearby-oscillations.md) describes many disjoint pairs of close target sums on any hypothetical pointwise root.

## Ordinary-integer constructions

For every c>0 the following results use different infinite subsets of the nonnegative integers. The remaining error in each construction occurs at explicitly identified integers.

| Construction | What holds | Remaining obstruction |
| --- | --- | --- |
| [Consecutive intervals](critical-window-scale.md) | Uniformly r_A(n)/log n→c on successive [U,V] with V∼U²/(4 log U H(U)), where H can grow arbitrarily slowly subject to the conditions in the proof. The next U is (2+o(1))V. Every fixed shorter power interval through U^(2−δ) has bounded additive error. | The seed alone supplies W representations at 2Y+W+1. The converse in the note gives the limiting scale of the method when sparse self-pairs are negligible. |
| [Prescribed counts](prescribed-counts.md) | r_A(n)≥c log n−O(1) for every n≥2 and r_A(n)=c log n+O(1) outside N^(1/2+o(1)) exceptions through N. More general nondecreasing target functions with bounded dyadic increments are allowed. | Infinitely many upward spikes survive. Any globally logarithmically bounded set intersects this witness in at most N^(1/4+o(1)) summands through N. |
| [Global upper bound](global-upper-bound.md) | The normalized count has limsup c. It tends to c uniformly on the subpower windows in [controlled-spacing.md](controlled-spacing.md) and its subsequential limits can fill [0,c]. | Along intervening low-count intervals the normalized count tends to zero. See [the cluster-value proof](capped-cluster-values.md). |

The [earlier interval proof](almost-quadratic-windows.md) also has an explicit log-power endpoint and a bounded remainder in the harmonic measure of the gaps. The [coded-shift construction](coded-shifts.md) and [exceptional-set estimate](exceptional-exponent.md) give the underlying digit arguments. The prescribed-counts note credits the classical Erdős–Nathanson digit-basis construction.

## Finite cyclic groups

For every F(m)→∞ with F(m)≤m, each sufficiently large cyclic group admits a set whose ordered count is (1+o(1))F(m) uniformly over all residues. The witness can vary with m. The [all-moduli proof](all-cyclic-moduli.md) builds on [tagged parabolas](tagged-parabolas.md) and the [cyclic transfer](cyclic-and-integer-windows.md). The finite construction adapts the parabola method of Cilleruelo, Ruzsa and Vinuesa and uses the classical Weil bound. See [sources](finite-construction-precedents.md).

## Remaining mathematical step

The most direct unresolved issue is compatibility between adjacent scales. Freezing a finite prefix preserves old counts. The mixed pairs between the prefix and the new elements contribute at leading order on the next doubling interval. Both the modular theorem and the separated windows permit independent choices at later scales. Neither provides uniform control of that mixed term. The existing registered R1 reduction by @Iraeeee already uses compactness for finite rounding. A standalone fixed-band equivalence appears in formal/core/OrderedCompactness.lean. A finite-feasibility proof must use a wider band than the archived coefficient-one square-root band. The mean-square obstruction excludes that archived band at all sufficiently large horizons. dyadic-search.md and finite-row-cuts.md also give explicit small obstructions for individual prefixes.

## Reproduction

The formal modules and individual receipts are in formal/core. Lean is 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6), with Mathlib pinned at 0df444a360eaa60ab8c11dca51a86af692955474 and formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Compile MixedShiftBijection and PrefixCompactness to .olean first when checking their dependents. PairCount uses the specified Mathlib modules. Numeric replays from this directory:

```shell
python verify_coded.py
python verify_digital.py
python verify_prefixes.py
python verify_parabolas.py
python verify_cyclic_windows.py
python verify_all_moduli.py
python verify_dense_seed.py
node verify_balanced_prefix.js
node verify_harmonic_profile.js
python verify_wider_band.py
node verify_row_cuts.js
node verify_shifted_seed.js
node verification/verify_draft_identities.js
```

[The promotion audit](verification/promoted-source-audit.json) compares all 14 helper source blobs at the audited checkpoint against their local copies. The [individual receipts](formal/core/receipts) give the exact scope of the Lean checks. The main asymptotic results are presented as ordinary mathematical proofs. There is no upstream filing for this root.
