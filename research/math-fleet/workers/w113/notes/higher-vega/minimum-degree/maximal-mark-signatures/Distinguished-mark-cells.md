# One distinguished weight in the maximal-profile graph

Let the eleven marked Grötzsch profiles and the five hard profiles have the actual disjointness adjacency in `verify_signature_maps.mjs`. Give each site a nonnegative real mass. In the original pentagon, its five satellites and the five hard sites, take the mass to be constant within each of these three orbits, except at one distinguished site whose weight is arbitrary. The original apex also has arbitrary weight. Scaling the total to one gives four free parameters for each choice of distinguished orbit. Rotation reduces the possibilities to sites 0, 5 and 11.

The following closed simplexes of capacities admit a real half of unordered energy at most 1/50.

| Distinguished site | Generating rays | Original simplexes | Certified | Open indices |
|---|---:|---:|---:|---|
| 0, on the original pentagon | 20 | 24 | 21 | 14, 16, 17 |
| 5, on the satellites | 13 | 11 | 7 | 3, 4, 6, 7 |
| 11, among the hard profiles | 13 | 13 | 7 | 1, 2, 3, 4, 5, 6 |

This enumeration covers the region in which all independent sets have mass at most 2/5. In each five-coordinate system the defining inequalities consist of the five nonnegative axes and the capacity bounds for the maximal independent sets of the original sixteen-site graph. Intersecting four independent bounding hyperplanes determines every extreme ray. Pulling successively from the designated rays onto all opposite facets gives the listed full-dimensional simplexes.

The checker reconstructs this geometry from the actual adjacency. Each lottery term prescribes a feasible physical half at every corner of a leaf. Interpolating the five halves by the barycentric coordinates preserves mass and coordinate capacities. The expected energy is quadratic in those coordinates. Its symmetric slack matrix either has nonnegative entries or admits the positive-semidefinite minorant checked in `quadratic_minorant.mjs`. Each certified leaf therefore covers all real interior and boundary points. Physical half transfers and rounding give the ordinary floor-half consequence on blow-ups. The three tables together have 152 certified leaves, 466 lottery terms and 2,280 unordered polarization checks. Fifteen leaves use a semidefinite minorant.

Run `node verify-distinguished-cells.mjs` beside `distinguished-cells.json`. The optional `--require-complete` also demands that every original simplex be settled. This is a partial four-dimensional extension of the result with constant weights on all three five-site orbits.
