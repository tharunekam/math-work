# Complete ordinary 133-point tables with order-eleven symmetry

The 266 base triples in `first-11-planes.json`, developed modulo eleven on the twelve physical point layers with point 0 fixed, cover all 8,778 pairs exactly once. Every 11-element physical point orbit is a cap. The eleven rooted STS(13) copies on the (3,2,1) support with second-layer distance four are simultaneously realized as actual closed subsystems.

The table's exact triple-generated hull profile is 2,926 triples generating three points, 2,860 triples generating thirteen, and 377,520 generating the entire system. It has eleven planes of order 13, all through the fixed point. This is a positive gluing calibration at the full ambient order. It does not meet the requirement that all noncollinear triples generate 13 points.

`verify.mjs` develops the base triples, checks pair coverage and order-eleven equivariance, and exhausts one representative of every orbit of unordered physical triples. A partial closure reaching 67 points is necessarily the entire system: a proper Steiner subsystem of order s in order 133 satisfies 2s+1 ≤ 133 by multiplication with an exterior point. For closures of size 13 the verifier stores and deduplicates every physical point set.

The completion first freezes all prescribed plane lines and the six orbits of root rays. Starting from the remaining pair-orbit columns, it selects an admissible three-column orbit with at least two empty columns. A formerly occupied third column displaces its mutable triple. Starting at seed 73921 the original positive table filled every column in 1,387 steps. Result verification depends only on the published base triples.

Run `node verify.mjs` in this directory.
