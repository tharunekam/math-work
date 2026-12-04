# Fixed-anchor search with the mod-three path potential

## Status

`SevenFixedStrong.lean` is a complete draft awaiting its own Lean compilation. It imports the verified `SevenFixed` API, the compiled `SevenModThreePotential` module, and the verified `SevenMersenneTail` helper. No exact target proof, completed search certificate, or successful compilation of this new integration is claimed yet.

## Exact change

The accepted `path_bound` is instantiated with the piecewise potential from `SevenModThreePotential`. The selected three-bottom roots satisfy `3 ∣ q+1`, so they receive the smaller factor `H(q) = 2(q+1)/(2q-1)`. Anchored roots retain the prior upper bounds through `weight q ≤ B(q)`. Roots whose successors are powers of two use the verified `SevenMersenneTail.mersenne_tail_bound`: distinct Mersenne primes other than 3 have successor exponents separated by at least two, giving the sharper tail factor `3*(t+1)/(3*t-5)`. The prefix state supplies exclusion of the prime 3.

The old prefix/state, prime-candidate machinery, and `SevenFixed.SharpCert` type are reused. The original `SevenFixed.lean` is not edited by this integration. Its provenance and the credited exponent-five PR remain applicable to the copied envelope and certificate traversal; the new potential and its integer fraction are stated explicitly.

For `W = O.map (anchorCut xs V)`, `w3 = threeCut xs O V`, and `c = ledgerLeft X`, the executable class fraction is:

- numerator: `succProd W * (2 * (w3+1))^c`;
- denominator: `precProd W * (2*w3-1)^c`.

`sharpOk` multiplies this fraction by the prefix abundance and the sharper pure-power-of-two tail `3*(t+1)/(3*t-5)`, then compares positive integer cross-products. The proof of `sharp_kill` establishes all denominator positivity facts and relates the exact integer computation back to the rational product bound.

## Verification plan

Compile this source and its appended recursive `#print axioms SevenFixedStrong.sharpSound` in one process after the shared prerequisite split/check window. The one recursive audit covers the potential, prime-gap, cardinality, rational-fraction, and traversal lemmas used by the final soundness theorem. It avoids a second import of the large accepted closure. Canonical submission will inline only required proof code and omit development audit commands.
