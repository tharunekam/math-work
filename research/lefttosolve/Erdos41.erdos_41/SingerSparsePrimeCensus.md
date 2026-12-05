# Projective quartic rank census through characteristic 73

All normalized degree-four chart presentations for every prime q≤73 were evaluated against the rank deadlines aᵢ≤i³. The 21 fields together give 2,816,355,568 line/multiplier presentations. Exactly 5,623,104 survive the second rank. The largest chart-only initial length is nine, attained at q=11 by the prefix [0,2,15,61,81,197,242,351,413]. Its full unrestricted continuation tree under the unit-price deadline reaches rank 19 in five ways and has no rank-20 extension. That last count is specific to the indicated nine-term prefix.

For each prime a primitive element is found by traversing the multiplicative orbit of a quartic quotient. Every nonzero residue occurs in the orbit of 1, which proves the quotient is a field. Write v=q³+q²+q+1. Every line through 1 with a degree-four generator has the form span(1,z). Subtract a constant term from z and normalize its first nonzero remaining basis coefficient to 1. Exclusion of z in the unique quadratic subfield leaves q(q+1) lines. Their logarithmic charts are {0} ∪ {log(z+c) mod v : c∈Fq}. Every unit multiplier mod v is included. Translating an arbitrary point to zero corresponds to dividing the original field plane by that point, so its resulting normalized plane appears in this list.

A unit multiplier u is a candidate for rank two exactly when some nonzero exponent r in the line satisfies ur=d mod v for some 1≤d≤8. Set g=gcd(r,v). Only d divisible by g need examination. Solve (r/g)u=d/g mod (v/g) by Euclid, lift the solution in g ways and retain unit residues. Deduplicate these candidate multipliers. Every discarded presentation has exact attainable prefix length one. The verifier independently scans every unit multiplier directly at all q≤29, comparing the complete histogram and every distinct five-term-or-longer prefix with the optimized version.

| q | normalized presentations | second rank reached | maximum initial rank |
|---|---:|---:|---:|
| 2 | 48 | 40 | 3 |
| 3 | 192 | 112 | 4 |
| 5 | 1440 | 352 | 6 |
| 7 | 8960 | 1224 | 8 |
| 11 | 63360 | 3760 | 9 |
| 13 | 139776 | 6048 | 7 |
| 17 | 411264 | 10672 | 7 |
| 19 | 1094400 | 22864 | 5 |
| 23 | 1837056 | 26536 | 4 |
| 29 | 5846400 | 53632 | 5 |
| 31 | 13713408 | 110248 | 5 |
| 37 | 27535104 | 156368 | 4 |
| 41 | 33558336 | 155664 | 4 |
| 43 | 54489600 | 230064 | 4 |
| 47 | 55443456 | 196280 | 4 |
| 53 | 115395840 | 322264 | 4 |
| 59 | 197107200 | 445080 | 4 |
| 61 | 422071200 | 892232 | 4 |
| 67 | 522518528 | 917032 | 5 |
| 71 | 618347520 | 967144 | 4 |
| 73 | 746772480 | 1105488 | 4 |

The census concerns exclusively points belonging to the finite chart itself. One can break the chart at any rank and continue with ordinary B₃ integers; the known rank-20 witness does precisely this. A qualifying finite chart need not be optimal for the unconstrained continuation problem.

Run `node verify_singer_sparse_census.mjs` to reproduce the characteristic table, every histogram and the prefix examples. Each JSON record supplies the actual primitive polynomial, normalized line, multiplier and rank data. Run the existing `seededPrices` routine for the q=11 prefix with target 21 and all results enabled to obtain the complete rank-count sequence 1,75,3097,50285,359471,1009720,1033535,351607,35549,902,5,0,0 (2,844,247 nodes).
