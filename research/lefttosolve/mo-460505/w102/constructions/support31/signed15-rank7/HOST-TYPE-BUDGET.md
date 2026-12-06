# Exact positive-host types in the fifteen-residue score-four frame

Continuation of SCORE-FOUR-FRAME.md. Conditional on the rank-seven histogram with fifteen weight-four and sixteen weight-three shorts. No completed ambient construction is asserted.

Let Y be the 168 possible weight-three directions, R the fixed fifteen residue directions, and E the 210 distinct residue secant points, each labeled by its unique residue pair. The sixteen actual weight-three shorts form a subset of Y extending R to a cap, with eight in each of the eight residue-free hyperplanes. No vector host may be contained in a residue-free hyperplane.

## Exact domains

Of the 14,028 pairs in Y, 84 have a residue point on their secant and are impossible in a cap extending R. Of the remaining 13,944 pairs, 7,896 have no point in E, 4,704 have one point in E, and 1,344 have two points in E. The last two cases correspond to 7,392 cap quadrangles with two residue and two Y points. In the double case the two labels are distinct, since a line containing two residue points would violate the cap condition if it contained any Y point.

There are exactly 7,392 candidate all-positive hosts with two residues and two Y points. Of these, 4,704 contain no residue secant label besides their hosted residue pair; 2,688 contain exactly one additional label. An actual host of the latter type forces that additional residue pair to be missing: both endpoints cannot be in this plane, which has exactly two residues, and its nonshort intersection point has a unique host.

There are exactly 5,208 possible all-positive hosts with no residues, after excluding every quadrangle incompatible with R and every plane contained in a residue-free hyperplane. Their two simultaneous lower bounds on missing positive pairs are:

| missing residue pairs | minimum missing cross pairs (R versus the four Y points) | candidates |
|---:|---:|---:|
|0|0|2184|
|1|2|1344|
|1|4|336|
|2|6|1008|
|2|8|168|
|4|8|168|

For the first bound, every label of E in the plane is forced missing. For the second, use the graph whose vertices are the sixty cross pairs (y,r). An edge joins two pairs with distinct Y endpoints whose secants meet at a nonshort point. If both were hosted, the unique host at that point would contain both Y endpoints and thus equal the fixed host, which contains no residues. The missing cross pairs form a vertex cover of the graph. Distinct connected components can be treated separately; for a vertex v with neighbor set N, the exact recurrence is min(1+cover(G-v), |N|+cover(G-v-N)). The two bounds refer to disjoint classes of positive pairs, so both apply simultaneously.

In particular the established budget M_R=19-R_0-R_3 (from SCORE-FOUR-FRAME.md) limits any individual host with t forced missing residue labels to R_0+R_3<=19-t. For two different hosts the sets of forced missing labels must be unioned, not added blindly. A double Y-pair in an actual cap that is hosted forces at least one of its two distinct residue labels to be missing; the two residue pairs cannot both be contained in the same host. These provide exact finite constraints for the subsequent joint support/host search.

## Independent replay

The Python discovery enumeration forms pair secants, groups by intersection point, and tests the resulting quadrangles. The companion JavaScript verifier verify-host-types.mjs instead enumerates each ordered independent triple and its four possible fourth quadrangle points, retaining each labeled four-set exactly once. For the mixed type it starts with a fixed residue pair and one Y point; for the nonresidue type it uses the three smallest Y indices. It independently reconstructs planes, distinct residue secant labels, and cross-pair graphs and computes exact minimum vertex covers. Both algorithms agree on all table entries. The published source was executed successfully and read back byte-for-byte. These classifications are necessary host-domain restrictions, not a full exclusion of the histogram or a Lean-kernel receipt.
