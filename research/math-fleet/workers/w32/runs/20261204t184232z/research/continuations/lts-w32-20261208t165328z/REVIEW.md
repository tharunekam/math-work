# Independent arithmetic review of common-ideal confinement and radial parity masks

The local Python replay generated the Gaussian products by enumerating one flipped prime in each block, all multipliers of positive norm up to T, and canonical quarter-turn orbits; it sorted by norm then lexicographic representative. It balanced by retaining the same number of orbits of even and odd radial norm, so the two colors are automatically disjoint. The independent JavaScript BigInt replay constructs the block products first, then combines blocks and uses a different loop order for actual collision triples. All complete mixed-distance palettes and both-color pin statistics agree. All distances are integer squared norms; the square-root distance palette has identical cardinality. Both colors contain every point in each chosen orbit, not merely a subset of ordered word representations. Duplicate coordinates are removed before balancing.

Each word flips exactly one prime per block of size three; any two words agree at a prime in each block, so each actual mixed label is divisible by a prime in each block. Every actual label was checked, and all five complete spectrum gcds equal one. The largest squarefree period is 1434547546099009745. Its physical height divided by q is at most sqrt(16/q)<3.4e-9. For the two-block cases the same upper bound is sqrt(64/1374638785)<0.000216. These fixed finite blocks have positive but not growing weighted reciprocal mass; arbitrary many blocks can be chosen but these experiments do not certify asymptotic compression. The finite parameters, symmetry, parity masks and balancing order were chosen by the worker.

The actual results are:
| n per color | T | K | min pinned row (both colors) | max pinned multiplicity |
|---:|---:|---:|---:|---:|
|144|12|1735|133|7|
|396|28|10304|351|9|
|864|64|49377|738|14|
|324|8|6162|316|6|
|648|16|23546|628|8|

These are actual repeated labels, but even the smallest pinned row remains linear in n. The common-ideal threshold identifies many uniquely labeled points, even in masks with variable full positions. The Python and JS independent audits check every actual equal-label triple in both colors, including norm-difference identity, E,F,G decomposition, common isotropic determinant relations, and the stronger Q*(M/E) <= 4TF² (JS). The equal-radius strengthening was checked separately in JS for every such triple. The intrinsic pair-conflict predicate was independently checked on every far edge. No extrapolation from a residue envelope is used.

Ordinary review of the proof: d primitive implies its reduction mod p is nonzero; for isotropic d, its perpendicular space is exactly its span, including characteristic p odd. The identity for b dot d follows by expanding N(b)-N(c) = 2g b dot d-g²M; c similarly. For F, perpendicularity to a nonisotropic vector and zero norm force the zero vector, by the two-dimensional Lagrange identity. All prime divisibility statements are squarefree products of distinct primes and F² divides N(a), so F|U. The refined size inequality cancels positive factors only. The global cutoff does not require graph metric properties in the presence of wildcard slots, since p>4T³>T excludes full points at p. Strict-majority neighborhoods overlap. The prior sharpness example concerns assigned word conflicts, while the new bound concerns actual nonzero orientations; these are not interchangeable. At a unit pin the old W,D example has actual conflict W (D slots at b are full), W/T -> 1, so the linear actual threshold order is sharp.

This is same-worker independent arithmetic implementation and ordinary proof review, not external human review. The standalone Lean interfaces are uncompiled and not added to the verified aggregate. Local lean/lake/elan absent, direct GitHub DNS failed, and the corrected hosted research checker remains queued as of the first status lookup; root is open. No official checker acceptance or publication claim.
