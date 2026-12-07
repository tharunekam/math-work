# Terminal five-hole pair and row certificates

Canonical index 8847 contradicts its signed pair intervals. Indices 7758 and 8952 contradict exact row-event inequalities. The input records are copied from the actual 48-entry roster at blob bf5937bd2d2adacda1ee90b621dfe68cef48ec40. Vertex indices 0 and 1 have signed degree 38, the remaining eleven have signed degree 37, and bit h of each incidence signature specifies membership in hole h.

## Prerequisites and pair intervals

The eleven-point ordinary cap at H1 is 93 following the independent E94/H1 exclusions. The twelve-point caps at H1,H2,H3 are 123,125,126. Other small ordinary caps are retained in the independent pair generator. The uniform F≤124 at order twelve, F≤161 at thirteen, and the previously documented low-hole caps underpin those values. The analytic eight-row exclusion at tree 1963480e0bbd5c788e66b8c05b79e6cd75c993a3 bounds every outgoing row by seven.

For each pair q=c−h, its incident row sum is twice the signed degree. For a vertex subset X, the sum q(X) equals F(X)+F(V minus X)−F(V)+sum of signed degrees in X. Both F terms are bounded from above by the appropriate ordinary cap minus contained holes, and from below by minus the number of contained holes. The independent propagator updates lower and upper coordinates synchronously and traverses the inequalities in a different order than the primary generator.

For 8847, the ten coordinates on X={0,1,4,5,6} become fixed with sum 65, whereas the subset cap is 64. The independent implementation reaches the same contradiction on its fifth sweep.

## Explicit directed row domains

A row at u is an outgoing mask excluding u, of size at most seven, that creates no fork on a designated hole. Its own C(d,2) forks fit its given incident fork count. Each destination v consumes d−1 units of pair uv fork capacity. Each pair of distinct destinations consumes one unit of their pair capacity. All retained masks are enumerated explicitly.

For any directed realization, averaging its row indicators over the automorphism group preserving signed degrees and the hole family produces a value x_j in [0,1] for every orbit of labelled rows. A fixed vertex, pair or subset inequality can be evaluated by summing the indicators of all labelled row events involved. In the averaged system, each occurrence of an orbit variable contributes its multiplicity. Thus integer coefficients can exceed one.

The primary model compresses a row by its coloured destination multiset across allowed hole permutations. The independent verifier builds actual permutations of the thirteen vertices and uses union-find to form all row orbits. It reproduces all 1,125 row orbits among 20,536 labelled masks for 7758 and all 1,376 row orbits among 24,312 masks for 8952. Auxiliary low-source variables have coefficient zero throughout both certificates.

## Integer inequalities used

The selected rows use only incident vertex fork bounds, pair fork lower bounds, ordinary caps on induced subsets and source counts. The latter are needed only for 7758. For a subset U, every four vertices whose rows inside U have size at most one must contain a designated hole, since there can be no fork inside that four-set. The independent verifier enumerates all submasks of U and all hole-free four-sets to recover the maximum possible number of such low-source vertices.

Each selected row records its exact sparse integer coefficients, right-hand side, nonnegative integer multiplier and mathematical label. No clone inequalities, monotone operations, lexicographic normalizations or floating-point signs appear in either final certificate. The independent generator exactly reproduces every selected coefficient and bound.

For x between zero and one in every coordinate, the minimum of a combined row c·x is the sum of its negative coefficients. For 7758, combining 32 inequalities gives a minimum of −67,218, above the required upper bound −204,534 by 137,316. For 8952, 17 inequalities give a minimum of −31,644, above −261,915 by 230,271. All arithmetic is performed with BigInt.

Run node replay.js for the independent input, coefficient and exact certificate checks. The numerical solver is unnecessary for replay. The computations completed in V8; native Node execution and a Lean kernel replay of the two concrete matrices remain pending.
