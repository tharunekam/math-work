# Checkpoint 19: shared-primary characters before coefficient selection

The full nine-positive-distinct-cube problem remains open. This checkpoint works only on the fixed rank-7/9/10 original-row surface, with its nine native affine cosets.

## Exact three-prime character join

For primes 71, 251, 107, all three native reduction images are cyclic, of orders (24,84,36), (72,252,108), (72,252,108) respectively. If J is the image in the product of the three cyclic groups, set m_i=gcd(N_i,lcm_{j≠i} N_j). Multiplication by the lcm annihilates the other coordinates of any lift and generates m_i G_i. Thus the product of these private kernels lies inside J. J is exactly the inverse image of the joint quotient image. The shared moduli are (12,12,12), (36,36,36), (36,36,36).

Breadth-first enumeration of the joint quotient and independent integer row-lattice index calculations give image sizes 1728,15552,15552. In the chosen labels the rank-9 relation is x-y+z=0 mod 3; the rank-10 relation is x-y=0 mod 3. The index computation proves these are the complete dependencies. Rank 7 has no dependency. The full joint image sizes are 72576,653184,653184.

The exact weighted join counts all homogeneous ratio-product triples simultaneously at the three primes, with zero/infinity handled conservatively. At cosets 0,2,7 there are 18,543,009,736 passing point triples out of 30,964,502,344,237,056; at the other six there are 17,067,551,328 out of the same denominator. All nine cosets survive. The per-prime weights were independently audited by direct exhaustive homogeneous triple tests, and the final sum was independently recomputed from three 3x3 histograms and the two exact mod-3 linear relations. Naively treating the primes as independent is not exact. This is a periodic necessary condition, not a rational-point count.

## Early-prime search

Reorder the full-point beam to begin 71,251,107,79,11,17; retain six representatives per native rank-7 coset. The shared-character restrictions were quantified before the representative search. The beam itself fixes full points and uses heuristic LLL/Babai choices; it is not exhaustive across the allowed quotient classes. Across 1103 exact conditional tests, 56 parents have no extension at any height in their recorded affine lattice. 12 selected terminal representatives satisfy 24 primes, and all fail the fresh prime 331. The independent BFS/Schreier-HNF and convolution audit checks all counts, native membership, history and kernel indices.

Scanning all 195 other good primes <=1500 for unrestricted final-kernel projections gives individual-prime exclusions of 12 of the 12 terminal affine classes (see summary). No claim is made for discarded branches. The new 24-prime terminal classes are necessarily different from the prior 12 excluded 20-prime classes, because they pass the additional four primes jointly.

Reproduce by evaluating primary-join.js with the nine pinned input blobs keyed by basename with text and blob. Run early-beam.js on the same input; compare metadata and the step files, then evaluate early-audit.js(files,metadata,steps) and residual.js(files,metadata). The shared-character calculation is complete for its three primes; the early beam is a separate heuristic selector, not an exhaustive implementation of the character CSP.

Next: All selected terminal affine lattices now have a single-prime obstruction. Build a character CSP with the exact rank-9/10 mod-3 joins and include the new obstructing primes before choosing representatives; explore different primary labels instead of repeatedly fixing full points. A new constructive family also remains open. No rational witness, root Lean source/checker, submission, landing or prize. No external review claimed.
