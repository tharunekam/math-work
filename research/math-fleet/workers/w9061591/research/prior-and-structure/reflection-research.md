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
