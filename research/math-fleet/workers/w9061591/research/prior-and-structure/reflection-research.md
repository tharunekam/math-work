# Finite periodic reflection of the Wilson measure

The candidate theorem `W9061591.WilsonReflection.periodic_site_reflection_positive` is in `WilsonPeriodicReflection.lean`. For each of the four possible time axes, on every torus of side (2h) with (h>0), it asserts

```text
0 ≤ ∫ U, (star (F (reflectConfig t U)) * F U).re ∂wilsonLaw g l β haar
```

Here the link variables and the normalized compact-Haar Wilson law are the registered definitions. The complex observable is continuous and depends only on links in the closed positive half of the lattice. The real coupling can have either sign. The construction uses the two *site* reflection planes. It proves a finite-lattice statement and does not construct the continuum Hilbert space, verify ordered analytic continuation, or give a spectral gap.

## Dependency order

| Module | Main obligation |
| --- | --- |
| WilsonLatticeReflection | The reflected time link reverses orientation. Spatial plaquettes reindex directly. A temporal plaquette is conjugate to the inverse of the reflected plaquette. Summation preserves the actual Wilson action. |
| WilsonReflectionLaw | Permuting link coordinates and inverting the temporal ones preserves the compact-Haar prior and the normalized law. |
| WilsonHalfIndex, WilsonHalfGeometry | Classify the two fixed spatial slices, prove reflection exchanges the open halves, and check locality on each of the four boundary links of a plaquette. |
| WilsonSiteGluing | For configurations agreeing on the fixed links, twice the glued energy equals the sum of the two half-energies. Each half-energy counts positive plaquettes twice and boundary plaquettes once. |
| WilsonIndependentLinks, WilsonReplicaPrior | An injective selector extracts iid coordinates from a finite product. Three independent Haar fields supply common boundary, positive links and reflected negative links; the resulting field has the original prior. |
| WilsonReflectionSquare | Fubini and independence turn the unnormalized reflected quadratic form into the expectation of an absolute square, including the conditional dependence on the fixed links. |
| WilsonPeriodicReflection | Positivity of the exact partition function transfers the square identity to the normalized Wilson measure. |
| WilsonReflectionTrace | At an individually fixed site a purely spatial centered standardized trace has zero mean and unit reflected norm on every finite running lattice. This probe pairs the same time slice. |

A separate construction, `WilsonExponentialGram` → `WilsonPositiveType` → `WilsonBoundaryPositive` → `WilsonBoundaryIntegral`, treats positive coupling and a boundary weight presented as a product of paired crossing holonomies. It uses the actual matrix trace coordinates and the nonnegative power-series coefficients of the exponential. The even-torus site-reflection proof has no dependence on that construction.

## Exact finite diagnostic and verification status

The check `node check-rectangle.mjs --site-reflection` uses the 24 unit Hurwitz quaternions represented by integer coordinates and deterministic four-dimensional fields. At 1d6ef368373c572aec3a5d292ce81aafabf0765c it verified 475,200 oriented plaquettes in 60 fields, including 168,543 cases where dropping the bottom-link conjugation changes the product. It also checked exact two-half gluing on 144 pairs of boundary-matched configurations, including 82,944 boundary plaquette comparisons. The JSON records numerical counts. The Lean sources above are research candidates awaiting individual native checks; run and axiom receipts determine the verified subset.

The independently checked joint marginal theorem on the same worker concerns parallel plaquettes in different slices. Exact normalized Haar product and zero covariance at coupling zero are in the x86 receipt at 6c9a25e7ed655959c4194228f4aecc12b55cffa2. Uniform event convergence for couplings tending to zero is in the receipt at 055c3ecdf757ec9f448e6a01deb12d2d84341b6c. The registered running coupling increases in the ultraviolet.

## Mathematical and formal precedents

K. Osterwalder and E. Seiler established positivity for lattice gauge fields in *Gauge field theories on a lattice*, Annals of Physics 110 (1978), 440–471. P. Menotti and A. Pelissetto treated reflections in planes containing sites for Wilson gauge theories with fermions in *General proof of Osterwalder–Schrader positivity for the Wilson action*, Communications in Mathematical Physics 113 (1987), 369–373. The worker construction above treats only compact pure-gauge link variables. [Osterwalder–Seiler](https://doi.org/10.1016/0003-4916%2878%2990039-8) · [Menotti–Pelissetto](https://doi.org/10.1007/BF01221251)

The Omega Institute’s `trureturing` repository already contains an independent Lean formalization of Wilson reflection positivity for a doubled finite box with crossing links. At snapshot `131bffa85f7409708215064b652bafc68b95fcdb`, its `GaugeData` accepts measurable finite-dimensional unitary representations; the box consists of two configurations of nonwrapping links and one independent family of boundary group elements. The file `ReflectionPositivity.lean` proves positivity for crossing plaquettes using real matrix features, exponential Gram integrals and seam Haar transformations. Its downstream `TransferOperator.lean` constructs a physical class via a separation quotient, and the top-level theorem gives a normalized positive quadratic form for nonnegative coupling. The formalization uses Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The present periodic-site proof was independently written against the registered torus, where spatial links in the two site planes are fixed. Identifying the external nonwrapping finite box with the registered periodic lattice would require a separate boundary equivalence. The explicit strong-coupling area bound in the external library requires a nontrivial central scalar and (80(\exp(βd)-1)<1); the registered ultraviolet running coupling is outside that estimate. [External formal theorem](https://github.com/the-omega-institute/trureturing/blob/131bffa85f7409708215064b652bafc68b95fcdb/D5/S3/Quantum/Gauge/LatticeReflectionPositivity4D.lean) · [External box and action](https://github.com/the-omega-institute/trureturing/blob/131bffa85f7409708215064b652bafc68b95fcdb/D5/S3/LatticeGauge/Basic.lean) · [External positivity proof](https://github.com/the-omega-institute/trureturing/blob/131bffa85f7409708215064b652bafc68b95fcdb/D5/S3/LatticeGauge/ReflectionPositivity.lean)
