# Every rotation group of order dividing six times a prime

Suppose all directed ratios of equal-length displacements of a finite planar set lie in μ_(6p) for some prime p. Every such set of n≥5 sites has two distinct positive distances with at most n unordered occurrences. No size or height cutoff is imposed on the sites. This is an ordinary proof of the indicated subcase of Erdős 132.

For p=2 use the twelve-direction theorem. For p=3 use the twice-odd-prime-power theorem. For p=5 the completed dyadic chart at 38ccda57845c84b442c24c37e21d8f24ae71599a applies. For p=7 the per-color order-42 theorem at 5e42f1f081b2990d515f717b7e71d0f1cc854267 applies. For p≥29 the independent uniform reduction at e77cf0a95e5a46056e420d155b0445302f533bab permits arbitrary prime factors ≥29 and arbitrary 2- and 3-primary parts. It remains to check p=11,13,17,19,23.

For these five primes the exact local graph proof of mixed-two-core.md applies using the original cyclotomic power-basis arithmetic. Select an asymmetric displacement with least absolute inverse norm and greatest physical length among ties. Its length must be abundant and its graph has a two-core with a vertex of degree at least three. Normalize such a star to one extreme ray 1 and record the other two counterclockwise rays up to reflection; every pair of rays makes an angle at most 60 degrees and no pair has prime-power order quotient. Every degree-one vertex in a partial placement has to acquire a new compatible neighbor unless two neighbors already exist. For all five orders the exact search eliminates each star before either finding a closed two-core or reaching the cutoff of nine. Thus every doubled direction is torsion. Apply the all-rational-angle theorem at 99c1b46719ae1ebdb92c6bf568d0fc3e9e8994bb.

| m | Initial stars | Partial placements | Largest visited size |
|---:|---:|---:|---:|
| 66 | 22 | 45 | 5 |
| 78 | 26 | 53 | 5 |
| 102 | 48 | 96 | 5 |
| 114 | 54 | 108 | 5 |
| 138 | 84 | 166 | 5 |

Each individual order in this table can also be used in the per-original-color mixed-conductor theorem. Every local comparison and extension is made inside that chosen color's graph and its relative step field, just as in mixed-two-core.md. The separate proof covering all multiples of six by one prime combines the five new finite grids with the specifically cited families. The full root statement is open. The local enumerations can be reproduced with `node six-prime-grids.mjs` and compared byte for byte with six-prime-grids.json.
