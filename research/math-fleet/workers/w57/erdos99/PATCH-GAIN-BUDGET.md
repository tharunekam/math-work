# Local cardinality-gain budget in genuine global optimizers

2026-12-12 UTC. Written proof for w57. Not Lean-checked. This result applies to EVERY original global optimizer, without replacing it by a connected or lattice optimizer.

Let A be a globally diameter-minimizing one-separated n-point set, n>=2, D=diam A, K=conv A. The diameter graph G has vertex set A and edge ab iff |a-b|=D. Denote its minimum vertex cover size by tau(G). We use the elementary fact that an interior point of K is strictly less than D from every point of K when K has nonempty interior. Indeed for x in int K and y in K with |x-y|=D>0, a small extension of the ray y->x would still be in K, contradicting diam K=D.

## 1. Aggregate exchange bound with an optimized residual cover

Suppose we have a finite collection of local replacements (S_j,Q_j) supported in closed regions W_j of pairwise distance >=1. Here S_j subset A intersect W_j, Q_j subset int K intersect W_j, each Q_j is one-separated and at distance >=1 from A minus S_j. Write
    S=union_j S_j,    g_j=|Q_j|-|S_j|.
Then necessarily
    sum_j g_j <= tau(G[A minus S])-1.                       (1)

Proof. Choose a minimum vertex cover H of the residual graph G[A minus S]; H is disjoint from S. Delete H and all S_j from A, and insert all Q_j. The original local compatibility guarantees separation from retained sites; pairwise support separation gives separation between inserted sets; within each inserted set we assumed separation. Because supports are disjoint, the resulting cardinality is exactly n-|H|+sum_j g_j. All retained original pairs have distance <D, and every new point is in int K, so all new pair distances are strictly less than D. If sum_j g_j>=|H|, take n points from this set and, if necessary, scale down by their minimum pairwise distance to obtain minimum distance exactly 1. The resulting diameter is strictly smaller than D, contradicting true global optimality. Since cardinalities are integral, (1) follows.

In particular, the sum of the positive integer gains of mutually separated successful patches is <=tau(G)-1, regardless of where the diameter terminals lie. The residual cover refinement is strict whenever the union of deletions makes the remaining diameter graph more coverable. Even zero-gain replacements that eliminate all original diameter edges are forbidden. There is no presumption that merely moving a site or producing a replacement unit triangle is a contradiction.

## 2. Bounded number of locally improvable centers

For R>=0 call a site p of A R-improvable if there exists a replacement supported in B(p,R), with new sites in int K, satisfying the above local compatibility and with gain >=1. Let I_R be the set of such sites.

On I_R form the conflict graph of centers at distance <2R+1. A greedy independent set removes at most (4R+3)^2 centers per step: all removed centers lie in B(p,2R+1), and their pairwise disjoint open radius-1/2 disks lie in B(p,2R+3/2). Dividing the disk areas gives the stated bound, including the center itself. The independent set supplies pairwise distance >=1 between closed support balls of radius R, so (1) bounds its size by tau(G)-1. Consequently
    |I_R| <= (tau(G)-1) (4R+3)^2.                          (2)
This also covers the possibility I_R is empty.

Every diameter endpoint is an extreme vertex of K: a nontrivial convex combination of other points cannot be at distance D from a fixed other point, by strict convexity of the Euclidean norm (or its squared norm). Thus in the noncollinear case tau(G) <= number of hull vertices <= perimeter(K) <= pi D. The first perimeter bound uses one-separation of consecutive hull vertices and the last is Cauchy's planar perimeter formula. In the collinear case int K is empty, so no R-improvement is possible. In particular
    |I_R| <= pi D (4R+3)^2.                                 (3)

Suppose a large triangle-free optimizer has the established matching of M>n/19 nonunit edges. Each R-improvable center is incident to at most one matching edge, so at least
    M - (tau(G)-1)(4R+3)^2
of the matching edges have BOTH endpoints not R-improvable (a negative bound is of course vacuous). This conclusion uses actual global optimality of the original configuration and permits arbitrary insertion coordinates, not just the phase-refill candidates.

A square grid with ceil(sqrt(n)) points on each side contains at least n sites of minimum distance >=1 and diameter <=sqrt(2)(ceil(sqrt(n))-1)<=sqrt(2n). Selecting n sites and scaling if needed gives D^2<=2n. (For n>=2 the selected sites have a positive minimum distance.) Thus if R=o(sqrt(D)), the right side of (3) is o(n) along a sequence of large optimizers with D->infinity; D->infinity follows from disjoint radius-1/2 disks. A fixed positive proportion of the nonunit matching must therefore survive with BOTH endpoints admitting no such local cardinality gain. More explicitly, an extraction of one radius-R improving endpoint from each of the M edges would contradict optimality whenever
    D > 38 pi (4R+3)^2,
since M>n/19>=D^2/38.

## 3. What the bound does and does not establish

(1) optimizes the cost of eliminating original diameter pairs jointly over simultaneous arbitrary local replacements. (2) and (3) impose a genuine mesoscopic local saturation constraint on the hypothetical triangle-free optimizer's nonunit matching. They do not themselves force a gain at any matched edge.

The companion PERIODIC-REFILL-BARRIER.md gives explicit nonoptimal finite configurations with the same near-unit triangle count, the same denominator exclusion, and no local cardinality gain at the protected matched endpoints even on a fixed macroscopic radius. It follows that the additional step cannot be merely a consequence of those local quantitative properties. A useful next route is to exploit true global optimality through a coherent compression or to compare the residual diameter cover against a simultaneous nonlocal exchange, rather than trying to infer a gain from each isolated almost-unit triangle.
