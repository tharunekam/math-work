# Single-vertex inward flips force a linear shell of original blockers

2026-12-14. Written mathematics only. Conditional on the integrated regular-hull skeleton and its arbitrarily small strict-mobile-slack realization from INTEGRATED-SINGLE-ROW-REFILL.md. Let D>=160, R=D/2, t=1/D, c=sqrt(1-t^2), r the number of unoriented classes, and x a regular hull vertex. The full optimizer is A. The claims below concern ORIGINAL coordinates even though a slack realization is used in the contradiction.

## 1. A single reflected hull vertex cannot be free

In local coordinates centered at x with the positive first coordinate directed radially outward, its two adjacent regular unit-hull neighbors are (-t,+c),(-t,-c). Reflect x across their joining line to y=(-2t,0). Thus both adjacent distances at y are exactly one, and |x-y|=2/D. The point y is in the strict interior of H.

Claim: some original site z other than x and its two adjacent hull vertices satisfies |z-y|<=1. Otherwise, all these finitely many distances are strictly >1. Replace x by y'=(-2t-e,0) for sufficiently small e>0. Then its distances to both adjacent vertices are also strictly >1, and all other strict lower distances persist. The new site remains strictly interior. Loosen the old nonskeleton labels by an arbitrarily small movement fixing the original skeleton; choose the movement small enough to retain all strict distances to y'. Now delete x from S, add y' to the fixed nonskeleton population, and apply the single-exceptional-row angular deformation to the remaining skeleton. Choose the exceptional row to be the original diameter chord incident with x. All other original active diameter chords shorten, all surviving unit edges remain unit, and the fixed nonskeleton sites and y' have strict clearance from the remaining skeleton and strict upper slack. The resulting n-site set has diameter <D, contradicting genuine optimality. Note that the deleted x may have additional original unit contacts; they do not need preservation. This proves the claim without assuming degree two.

No nonadjacent hull vertex can be such a z: its original distance to x is at least the two-step chord 2c, hence its distance to y is >=2c-2t>1 for D>=160. Thus z is an ORIGINAL nonring site. In particular every hull vertex x has a nonring blocker with
    1 <= |z-x| <= 1+2/D.
Write z=(-a,b) locally. One-separation from x and the upper bound |z-y|<=1 imply a>=t and a<=1+2t. One-separation from the closer adjacent vertex gives 2c|b|<=a^2+b^2-2ta. The blocker upper bound gives a^2+b^2<=1+4ta-4t^2. Combining,
    2c|b|<=1+2ta-4t^2<=1+2t.
Hence |b| <= (1+2t)/(2c), and a>=sqrt(1-((1+2t)/(2c))^2). Blockers are concentrated near the inward normal, not arbitrary near neighbors.

## 2. Each original nonring site can block at most two hull vertices

A blocker is within L=1+2t of each hull vertex it blocks. Three hull vertices within that distance of the same z would have pairwise distances <=2L. The three-step chord on the regular hull is sin(3 alpha)/sin(alpha)=3-4t^2, with alpha=pi/(2r); this is >2+4t for t<=1/160. All longer cyclic distances up to the antipode have still larger chord lengths. Thus any two of these three hull vertices have cyclic distance <=2. For a cycle with 2r>=7, three distinct vertices with all pairwise cyclic distances <=2 must be three consecutive vertices (choose one as index 0 and inspect offsets -2,-1,1,2). Here 2r>=7 because D>=160. Let the outer two be x_- and x_+, their middle hull vertex x_0. Their separation is 2c, and their midpoint is at distance t from x_0. The parallelogram identity gives
    |z-midpoint(x_-,x_+)|^2 <= L^2-c^2 =4t+5t^2.
Consequently |z-x_0| <= t+sqrt(4t+5t^2)<1 for t<=1/160, contradicting original one-separation. So every blocker can be used at most twice.

Choose one blocker for each of the 2r hull vertices. There are at least r distinct chosen nonring blockers. Choosing one assigned hull vertex per distinct blocker gives a DISJOINT ORIGINAL matching of at least r shell-to-interior edges of lengths in [1,1+2/D]. If q hull vertices have no original unit neighbor other than their two adjacent ring vertices, the same argument restricted to those q vertices gives at least ceil(q/2) disjoint NONUNIT shell-to-interior near edges. No assertion that the original blocker distances are all strict, or that this linear matching is the verified bulk quadratic matching, is made.

## 3. Consequences and limitations

This is a new necessary shell condition derived from actual global optimality: one inward reflection that has no original blocker would produce a strict diameter-shortening motion, not merely another optimizer. The proof gives an explicit annular near-contact class at the sharper 2/D cutoff. It does not yet exclude the forced shell; a dense mobile population can provide the blockers. It does not prove exact triangles in the original optimizer, nor does it justify the integrated regular-hull assumptions for arbitrary optimizers. The unrestricted root remains open.