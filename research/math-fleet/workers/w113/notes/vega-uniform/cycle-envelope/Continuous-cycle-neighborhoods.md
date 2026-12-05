# Certified neighborhoods along every induced five-cycle direction

For every induced five-cycle C and every parameter t in [0,1], the exhaustive calculation supplies a feasible half attaining the tabulated M_C(t). Let w be any nonnegative weight vector of mass one, let u be the uniform weight vector, and let c_C be uniform on C. Put v=(1−t)c_C+tu. The sparse-half inequality holds throughout the closed L1 neighborhood

    ||w−v||₁ ≤ 4(1/50−M_C(t)).

Indeed, clip an attaining half to the new capacities and redistribute the lost mass to return to total 1/2. The loss is at most half the L1 distance because both capacities have mass one. In ordered energy the transport theorem bounds the cost increase by that loss. Dividing by two for unordered edges gives cost at most M_C(t)+||w−v||₁/4.

Only 194 affine witness intervals cover all 66 paths, with endpoint parameters 0, 13/38, 13/28, 13/18 and 1. Each interval uses a fixed full set and pivot. The endpoint vector changes linearly there. In units of 1/(130q) for t=p/q, the certificate gives all thirteen integer capacities and thirteen half coordinates. Every pair of adjacent endpoints has four checked ordered products, including both orientations of the mixed term. The 776 products agree exactly with the table of five target quadratic coefficient triples. Convex interpolation proves feasibility and recovers the target quadratic throughout the entire interval. The selected vectors may differ at a shared parameter because either attaining witness suffices.

At the widest parameter on each ray these radii reduce to 32/1025, 121/6200 and 31/700 respectively for the two-, one- and three-piece laws. The survey of all 66 radii is meaningful for the original graph whether or not the ray stays inside the registered all-low chamber. Twenty of the rays stay in that strict chamber for every positive parameter.

The finite table is the exact output of `node certify_tube_intervals.mjs` on the independently verified all-cycles.json. Its SHA-256 is 45783f3de2e719b79070bc6be3126fbefaa09aa705ca67ba63e720cd44bb984c. The fixed-center statement VegaCycleBalls.all_original_balls has its own native verification in progress. The continuous statement above follows from the stated exact certificates and the transport argument; a full real Lean composition for the 194 intervals is in progress.
