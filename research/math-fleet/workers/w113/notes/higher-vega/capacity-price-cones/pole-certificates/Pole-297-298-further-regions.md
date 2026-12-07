# Three more full-dimensional 297 cells and a diagonally scaled 298 region

The complete pulling flags [30,23] and [30,41] in representative 297 satisfy β ≤ 1/50, including their closed boundaries. The first flag has 203 original generators. Sixteen feasible physical half policies have positive integer multiplicities of total 2,013,874,231,501,116,444,829,410. Fifteen independent tight coefficient rows plus normalization recover these weights exactly. The certificate stores them as decimal strings so that every verifier can recover the full integers. All 20,706 polarized coefficients are nonnegative. The [30,41] flag uses 34 genuine catalog selectors of total multiplicity 117 on 314 generators. All 49,455 coefficients are nonnegative. Both minima are zero.

The entire [30,18] cell is also certified. It contributes 474 physical generators, 74 policies and 112,575 nonnegative polarized positions. Its positive integer multiplicities have a 146-digit sum. The packet stores an ordinary JSON document in lossless gzip/base64 form. Its uncompressed SHA256 is `b2f79b946eca856782038f181a48200da35ed0f902f46446ecea1a17839efad6`. These three flags together with [30,22], [30,24], [30,31] and [30,32] certify seven of the eight original children of [30].

The same inequality holds throughout the convex hull of 2,634 of the 2,671 original generators of first-level 298[34]. Its 37 omissions are listed explicitly. The retained generators have rank 16. For the supplied mixture of 16 actual physical policies, form the symmetric residual Q as in the facet-8 proof. It has 916 negative off-diagonal positions among 3,470,295 unordered entries. Define the comparison matrix C by keeping the diagonal and setting each off-diagonal entry to min(0,Q_ij). The certificate gives a positive integer vector u, with default coordinate 1 and specified overrides. Direct integer arithmetic gives C u ≥ 0. In particular diag(u) C diag(u) is symmetric diagonally dominant with nonnegative diagonal. Its quadratic form is a sum of terms b_ij (x_i−x_j)² with b_ij ≥ 0 and nonnegative multiples of squares x_i². Thus C is positive semidefinite. Since Q has only nonnegative entries beyond C, Q is copositive. Interpolating the physical half policies on the retained generators proves the bound.

The exact checks in this directory can be reproduced by running

```sh
node verify-pole-297-large-weights.mjs pole-297-facets-30-23-exact.json
node verify-pole-297-large-weights.mjs pole-297-facets-30-41-exact.json
node verify-pole-297-large-weights.mjs pole-297-facets-30-18-exact.json.gz.b64
node verify-pole-298-facet-34.mjs
```
