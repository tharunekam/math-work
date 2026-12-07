# Exact two-coordinate Fibonacci frontiers

For 23 pair primes, the intersection of the separate A, B, and A+B bounds leaves an unresolved tradeoff between the two ordinary-index classes. Compute the full upper convex frontier for each of six squared-index phases and three nonempty free masks. In a fixed complementary squared-index class, the same residue r modulo the prime must be used for the two ordinary sides. For each r, count all (a,b) for F_(6a+2)+F_(6b+j)^2 and F_(6a+4)+F_(6b+j)^2 separately, using the same b class. Take the upper hull of all resulting pairs across permitted b classes.

Two exact implementations inspect 135,635,004 ordered pair positions each. One uses a Fibonacci recurrence and a residue dictionary. The other uses doubling, encodes the side into each residue, sorts typed arrays, and reconstructs the hull in reverse order. They agree on all 414 phase/mask frontiers, containing 934 vertices. The full hull improves 170 of the three-scalar regions and 666 of 2484 weighted comparisons in directions (1,2), (2,1), (3,2), (2,3), (3,1), (1,3).

For example, at p=4621 on support {7,11} and the full free mask, phase 0 has upper vertices (4,9),(7,4),(8,2). The largest possible coordinate values are 8 and 9, and the largest sum is 13. The old bound permits (8,5). The exact table limits the second coordinate to 2 when the first is 8. Phase 1 has (2,7),(7,5),(8,1).

Run `node verify-exact-pair-frontiers.js exact-pair-frontiers-??.json` to recompute both routings and check every original scalar maximum against the materialized 149-triple model. These are finite input improvements within the six-spoke obstruction analysis. A154258 for all integers remains open.
