# Exact minimum for two weighted six-cycle columns

Take the circulant on Z/12 with differences ±2 and ±3. Give each even
site mass a and each odd site mass b with 6(a+b)=1. Write M for the
minimum unordered edge energy over all half-mass selectors with 0≤s≤w.
Then

    M = min(max(a,b)/6, 3ab).

Its maximum over all such weights is 1/54, attained exactly when the two
site weights are 1/9 and 1/18 in either order. An ordinary 18-vertex
example replaces every heavy site by a pair of independent twins and
leaves each light site alone. The resulting graph is triangle-free and
6-regular; its minimum induced edge count on nine vertices is exactly
six. A direct enumeration of all 48,620 nine-vertex subsets independently finds
52 minimizers, representing 28 distinct site occupancy vectors. The graph has the original six-landmark obstruction. Every vertex
sees precisely two of the sites of a light column.

For the structural application, a biregular three-phase core yields a
physical homomorphism into this weighted graph. The displayed formula
therefore gives an upper bound on every physical graph in that family;
it gives the original minimum itself whenever all allowed host pairs
are complete between their fibers, as in a maximal graph with the
six-landmark structure proved in C6-boundary-half.md.

## Attainment and the exact lower certificate

Reflection interchanges the two columns. In units where one even site
has capacity z=6 max(a,b), each odd site has capacity 1−z, the whole
system has mass 6, and a half has mass 3. On [1/2,2/3] the minimum
raw energy is z; on [2/3,1] it is 3z(1−z). Divide by 36 for the
normalized energy. Two selectors attain these numerical upper bounds
for the full range 1/2≤z≤1.

* Take full sites 1,2,6,7,8 and residual 1−z on site 0. Its energy
  is z.
* Take full sites 0,1,4,5,8,9. Its energy is 3z(1−z).

For a lower bound, transfer mass between any two fractional coordinates
while preserving the box bounds and mass. The quadratic coefficient of
unordered energy along such a transfer is either −1 or 0. At least one
endpoint does not increase energy. A minimizing endpoint consequently
takes some subset of sites in full, at most one additional pivot partly,
and zero elsewhere. The 12 choices of pivot and its 2^11 disjoint full
subsets give 24,576 candidate policies. The pivot and its unused capacity
are affine in z, so their nonnegativity restricts each policy to one
closed rational interval. For all 16,248 feasible policies the script
computes the unordered energy directly from the 24 literal edges, then
subtracts the claimed minimum on its two domains. Each resulting
quadratic is tested at both endpoints and at its stationary point if it
is convex with an interior stationary point. Across 25,068 nonempty
pieces every value is nonnegative. There are 168 identically sharp
pieces (including degenerate domains where the tagged polynomial is
identically the target). Across the entire parameter domain, equality
events and endpoints of identically minimizing policy ranges occur only
at 1/2, 2/3 and 1.

## Complete real minimizing-selector loci

| Normalized heavy parameter z | Actual minimizing locus |
|---|---|
| 1/2 | Six isolated selectors |
| 1/2<z<2/3 | Six disjoint loops, each consisting of four straight line segments |
| 2/3 | The six loops and four additional isolated selectors |
| 2/3<z<1 | Four isolated selectors |
| 1 | Two isolated selectors |

To verify the real locus, take a minimizer in the relative interior of its
smallest box-and-half-mass face. Its unfixed coordinates must be pairwise
independent: a mass transfer between adjacent interior coordinates has
strictly negative quadratic coefficient and cannot have an interior local
minimum. On an independent set of free coordinates the energy is affine.
It is constant on the face precisely when all free coordinates have the
same marginal energy from the fixed coordinates. The exact replay enumerates
these faces with at least one minimizing endpoint and retains the inclusion-
maximal ones. At the two interior regimes and at the switch it also
computes connected components, endpoint degrees, and original
weight-preserving dihedral orbits. Representative vectors are in the receipt.

The face enumeration is certified over the entire real interval. A box-face
boundary occurs when a full-site mass sum equals 3; its coefficients have
absolute slope at most 12. Differences of two fixed-site neighborhood masses
have slope magnitude at most 8, since each site has four possible neighbors.
Any isolated change in feasibility or in equality of marginal slopes therefore
has reduced rational denominator at most 12. The original lower certificate
has already checked every other possible optimal-policy switching value,
including possible double roots. The replay verifies all the denominator-
at-most-12 walls and one interior point of each complementary interval,
47 rational parameter checks in total.

Run `node verify_c6_two_column.js` to reproduce c6-two-column-replay.json.
Its ordered policy stream SHA-256 is
4b38b52b54cf6b59b0bf4cff1848e7fdc0e380149fd1893416336a5bd381012f.

A second implementation, verify_c6_two_column_independent.py, uses Python Fraction
arithmetic, a separately generated box-face lattice, and direct unordered edge
sums. It independently reproduced all 25,068 nonnegative quadratic pieces,
the exact same policy-stream hash, and the five real minimizer-locus counts.
