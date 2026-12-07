# Erdős 25 — current research record

The exact [Erdős 25 statement](https://www.lefttosolve.com/p/Erdos25.erdos_25) asks for existence of logarithmic density with strictly increasing positive moduli, arbitrary integer residues and activation at the modulus. This worker holds the direct root. The unrestricted theorem remains open. The upstream submissions for descendants of the existing R1 reduction have independent owners.

## Two positive results

* **Arbitrary residues and restricted cofactors.** If \(q=d_qp_q\) with \(p_q\) prime, \((\log D(X))^4=o(\log X)\), and \(\sum_{q\le X,\,d_q>D(X)}1/q=o(1)\), then the delayed survivors have **ordinary natural density** equal to their limiting finite-prefix density. The note gives the proof, the cubic variant when prime digits have bounded multiplicity, and a construction showing where the unconditional counting estimate reaches its limit. [Proof](SoftCofactor.md) · [finite exponential estimates in Lean](SoftGuard.lean).
* **Coherent residues and polynomial-size representatives.** If every prefix through \(2^{j+1}\) admits an integer representative of size at most \(2^{Cj}\) for a fixed \(C\), then the delayed survivors have their limiting finite-prefix **logarithmic density**. The proof uses a translated divisor-interval estimate, the coherent selected-cell bound, and the unshifted multiples theorem. Other coherent families can be handled without a representative-height bound when prime factors satisfy additional conditions. [Polynomial translates](PolynomialTranslates.md) · [coherent divisor criteria](CoherentEdge.md).

The two arguments above are written proofs with cited analytic inputs. The following Lean files formalize a separate density theorem for disjoint congruence classes.

## Kernel-checked density results

For a nonempty indexed family of positive moduli \(q_i\), choose normalized residues \(0\le r_i<q_i\). Suppose each integer belongs to at most one of the full congruence classes. Delete \(n\) in class \(i\) only when \(n\ge q_i\), as in Erdős 25. The survivors then have both natural and logarithmic density
\[
1-\sum_i\frac{1}{q_i}.
\]
The theorem derives summability of the reciprocal periods from disjointness. The unrestricted root permits overlapping classes.

| Lean source | Proven statement |
| --- | --- |
| [SingleRayLimit.lean](SingleRayLimit.lean) | Counts one delayed arithmetic ray in a finite prefix and takes its normalized limit. |
| [RayNatural.lean](RayNatural.lean) | Disjoint arithmetic rays with first terms \(\ell_i+q_i\) have natural density \(\sum_i 1/q_i\). A finite-subfamily bound supplies the summability needed to take the limit through the series. |
| [HarmonicRecovery.lean](HarmonicRecovery.lean) | A finite summation identity transfers convergence of prefix means to convergence of harmonic means, including the logarithmic normalization used in the project. |
| [CanonicalDensityRecovery.lean](CanonicalDensityRecovery.lean) | For every set of natural numbers, `A.HasDensity d` implies `A.HasLogDensity d` in the project's definitions. The proof supplies its own argument for the upstream `proof_wanted` implication. |
| [DensityRemainder.lean](DensityRemainder.lean) | Removing a disjoint component of known density subtracts that density from the union. The file proves the precise equivalences for the ordinary and logarithmic predicates. |
| [DisjointSieve.lean](DisjointSieve.lean) | Applies these results to the delayed congruence sieve. When a disjoint remainder is added to the arithmetic rays, existence of logarithmic density is equivalent to its existence for that remainder. |

[AnalyticKernelReplay.json](AnalyticKernelReplay.json) records a fresh replay of these six files and their finite arithmetic companions. It includes the source commit, Git blob IDs, SHA-256 digests, toolchain and dependency revisions, compiler commands, exit codes, output, and axiom dependencies of the 32 inspected declarations. All eight files compiled with zero warnings. The [earlier finite replay](December7KernelReplay.json) is recorded independently.

## Where an unrestricted counterexample would have to live

[GrowingPrimeCutoff.md](GrowingPrimeCutoff.md) bounds the contribution of moduli with only finitely many large primes of exponent one. [CounterexampleReduction.md](CounterexampleReduction.md) gives an oscillation-preserving extraction. For every fixed \(\delta>0\), a single extracted counterexample would have increasingly many distinct prime divisors \(p\) of exponent exactly one above \(\log(3q)\exp((\log\log(3q))^{1-\delta})\). After deleting any fixed number of largest prime factors, the remaining cofactor would grow faster than every fixed power of \(\log q\).

The positive arguments control the contribution of new hits *outside previous exclusions*. A high-rank witness can cover almost every even integer in an otherwise simple sieve. The associated untruncated conditional-probability sum can diverge at every integer even with an arbitrarily small full Haar footprint. On the other hand, sharp contraction of harmonic mass after a fixed head fails already for two individually passing children. [Guard obstruction](GuardObstruction.md) · [finite conditional counterexamples](ConditionalIncrements.md) · [rough first-hit quotient scales](QuotientEntropy.md).

The remaining step is to control cumulative first-hit mass for unrestricted highly composite moduli and arbitrary residues, or to construct a single infinite family whose upper and lower logarithmic averages differ. Finite numerical discrepancies do not provide such an infinite family.

## Translations and first-hit periods

Fix a residue family. Let \(\beta\) be the Haar measure of its full union and \(\Lambda\) the limsup of the maximum deleted harmonic fraction over common profinite translates.

* **Extrema on prescribed digits.** Specify one lift for each allowed residue modulo every prime. If the number of excluded digits is subpolynomial in the prime, every nonempty relative open subset of the resulting product approaches both global harmonic extrema. Polynomial exclusion with exponent below one still preserves a positive fraction of any strict upper excess. The ordinary counting theorem allows exponents tending to one under the condition in its statement. [Wide sections](WideSections.md) gives the quantitative statements. [Restricted translations](RestrictedTranslations.md) gives a direct proof under a smaller digit bound. [Sparse pinned coordinates](SparsePinnedCoordinates.md) treats infinitely many fixed prime-adic values.
* **Averages on a prescribed product.** For independent uniform allowed digits, the ordinary and harmonic fractions converge in mean to \(\beta\) when the fraction of forbidden digits is \(o(\log\log p/\log p)\). Both lower densities equal \(\beta\) almost surely. The proof allows arbitrary distributions above each first digit and includes a maximal estimate. [Product recovery](SectionRecovery.md)
* **A strict excess would have many oscillating translations.** If \(\Lambda>\beta\), a compact set of phases attaining both extrema carries a probability that assigns at most \(\exp(-m/\log m)\) to each residue class modulo \(\operatorname{lcm}(1,\ldots,m)\) for all large \(m\). [Extremal translations](ExceptionalTranslationCapacity.md) A separate [prime-block estimate](PrimeBlockSimulation.md) quantifies the modulus size needed to reproduce a synchronized digit event with its small Haar footprint under the original activation rule.
* **Short periods in first-hit sets.** For each fixed \(a<\sqrt3/2\) with \(a\ge0\), the original moduli \(q\) admitting a full cylinder of period at most \(q\exp(a\sqrt{\log q\,\log\log q})\) anywhere in their first-hit set have summable reciprocals. Their entire activated union has ordinary density. The proof uses the disjoint-progression estimate of de la Bretèche, Ford and Vandehey. [Packing proof and dyadic refinement](DisjointCertificates.md) · [Cutoff-dependent certificates](AdaptiveCertificates.md)

The unrestricted question still requires an argument for arbitrary residues at every center. Mean convergence on a prescribed product and the conditional existence of exceptional translates address different quantifiers.

## Reproducible formal results

| Source | Statement checked |
|---|---|
| [FiniteObservation.lean](FiniteObservation.lean) | Finite observation of the delayed condition, existence and uniqueness of the first excluding index |
| [PairPeriod.lean](PairPeriod.lean) | Exact common-period CRT intersections for noncoprime moduli and the full weighted periodic second-moment formula for arbitrary real coefficients |
| [Collision.lean](Collision.lean) | Quadratic and second-moment bounds for the uncovered part of a finite periodic system |
| [FirstHit.lean](FirstHit.lean), [Dyadic.lean](Dyadic.lean) | Abel summation, transfer of prefix bounds, dyadic harmonic and weighted union inequalities |
| [MovingCenter.lean](MovingCenter.lean), [ShiftWeights.lean](ShiftWeights.lean) | Signed-center congruence comparisons, harmonic translation and a periodic-window bound |
| [Hazard.lean](Hazard.lean), [SoftGuard.lean](SoftGuard.lean) | Finite first-hit accounting, stopping charges, independent marking and preservation of a uniform discrepancy by weighted averaging |
| [Fiber.lean](Fiber.lean) | Exact delayed activation on an integer fiber and divisibility of the quotient period |
| [Conditional.lean](Conditional.lean) | A specific two-child failure after conditioning on the measured old-survivor harmonic mass, using exact rational arithmetic |
| [TranslationCost.lean](TranslationCost.lean) | Translation discrepancy witnesses, unique delayed-ray indexing and the scaled reciprocal budget |
| [Erdos25FirstHitRays.lean](Erdos25FirstHitRays.lean) | First-hit cell activation, early representatives, ray indices, divisibility and disjointness of certificate periods |

The [second published-source replay](December7KernelReplay.json) verifies the two new sources at commit `8c6e7c6dfac8f1fe52c4c6fd3213946df96c6665` against the same pinned project. It contains the exact commands, file hashes, stdout, exit codes, and the axiom inventory for fourteen named theorems.

Each source is standalone. From the target Formal Conjectures checkout run `lake env lean /absolute/path/to/Source.lean`. The native toolchain is Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. All 11 source blobs at commit `773c3cffa2315520e51ec4c049d2272f411e9905` were fetched anew from the worker branch and compiled independently. All 11 exited zero. The [published-source replay](PublishedLeanReplay.json) records each Git blob, SHA-256, exact command, Lean output, and exit status. The [common-period tests](collision-exhaustive.txt), [mixed-parent progression tests](natural-cofactor-checks.txt), and [exact conditional checks](conditional-survivors-checks.txt) use finite arithmetic and have a narrower scope than the analytic results.

The [atomic claim](CLAIM.json), [race check](ClaimRace.json), [fork inventory](ForkScope.json), and [original decomposition](Decomposition.md) preserve the original selection and provenance. Earlier special cases remain available in [NaturalPrimeCofactor.md](NaturalPrimeCofactor.md), [NaturalCofactorEndpoint.md](NaturalCofactorEndpoint.md), [RankRemainders.md](RankRemainders.md), and [HazardAccounting.md](HazardAccounting.md).
